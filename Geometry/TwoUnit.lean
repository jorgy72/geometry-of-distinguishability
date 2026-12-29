import Geometry.Register
import Mathlib.Data.Finset.Basic
/-!
 Two neurons as a choice of two intervals. The rule logit is affine in
 the two new activations. Tag is the constant 1. The final input has
 opposite signs, and so adds zero in either orientation.
-/
open Real
noncomputable section
namespace Duplex

abbrev Edit := Option (Bool × ℝ)

def allowed (L : Finset ℝ) : Edit → Prop
  | none => True
  | some (_,x) => x ∈ L ∧ |x| ≤ 1

def applyEdit (x : Point) : Edit → Point
  | none => x
  | some (true,r) => (r,x.2)
  | some (false,r) => (x.1,r)

def query (p : Point) : ℝ := 50000/120307*(1/2 + base p.2 + base p.1)
def test (w : List Bool) (e : Edit) (c : Bool) := query (applyEdit (run w c) e)

def correct (z : ℝ) (t : Bool → ℝ) := z ≤ t true ∧ t false ≤ -z
def detect (z : ℝ) (t : Bool → ℝ) := correct z t ∨ (t true ≤ -z ∧ z ≤ t false)

def score (p : Point) (x : ℝ) (c : Bool) :=
  50000/120307 * ((1/2+base x) + if c then p.1 else -p.2)

theorem score_left (w : List Bool) (x : ℝ) :
    test w (some (false,x)) = score (mapBase (first w)) x := by
  ext c; cases c <;> simp [test,applyEdit,query,first,mapBase,score,base_odd]

theorem score_right (w : List Bool) (x : ℝ) :
    test w (some (true,x)) = score (mapBase (second w)) x := by
  ext c; cases c <;> simp [test,applyEdit,query,second,mapBase,score,base_odd] <;> ring

def g : ℝ := 240614/1000000
def tau : ℝ := 1/10
def full (z : ℝ) := |z| ≤ 500/1000000
def tiny (t : ℝ) := 0 < t ∧ t ≤ 1/1000000
def encodes (p : Point) (m t : ℝ) :=
  |p.1 - (g+t+m)| ≤ t/10 ∧ |p.2 - (g+t-m)| ≤ t/10

def hit (x m t : ℝ) := |1/2+base x+m| ≤ 2*t
def level (m : ℝ) := arc (-1/2-m)/h

theorem valid_level {m : ℝ} (a : full m) :
    |level m| ≤ 1 ∧ base (level m) = -1/2-m := by
  have t := abs_le.mp a
  have p : base (level m) = -1/2-m := by
    rw [base,level,mul_div_cancel₀ _ hp.ne',cancel (by linarith) (by linarith)]
  have lb : 6/10 < tanh h := by
    have y := Dials.tanh_pos hp
    have c := Dials.tanh_square_lower h
    unfold h at *
    nlinarith
  refine ⟨abs_le.mpr ⟨?_,?_⟩,p⟩
  · by_contra! q
    have c := Dials.increasing (show h*level m < -h by nlinarith [hp])
    rw [tanh_neg] at c
    unfold base at p
    linarith
  · by_contra! q
    have c := Dials.increasing (show h < h*level m by nlinarith [hp])
    unfold base at p
    linarith

theorem zero_fails {p r : ℝ} {w : List Bool} {t z : ℝ}
    (l : full p) (j : full r) (d : tiny t) (s : |z-tau| ≤ t/10)
    (a : encodes (mapBase (first w)) p t)
    (b : encodes (mapBase (second w)) r t) :
    ¬detect z (test w none) := by
  have x := (abs_le.mp a.2).2
  have y := (abs_le.mp b.2).2
  have u := (abs_le.mp a.1).1
  have v := (abs_le.mp b.1).1
  have p0 := abs_le.mp l
  have p1 := abs_le.mp j
  have hz := abs_le.mp s
  have t0 := d.1
  have t1 := d.2
  simp only [g,tau,mapBase,first,second,base_odd] at x y u v hz
  simp only [detect,correct,test,query,applyEdit]
  rintro (⟨_,a⟩|⟨a,_⟩) <;> linarith

theorem score_near {p : Point} {m t z x : ℝ} (l : full m)
    (d : tiny t) (s : |z-tau| ≤ t/10) (a : encodes p m t)
    (w : detect z (score p x)) : hit x m t := by
  have xx := abs_le.mp a.1
  have yy := abs_le.mp a.2
  have v := abs_le.mp s
  have h := abs_le.mp l
  have t0 := d.1
  have t1 := d.2
  unfold g at xx yy
  unfold tau at v
  simp only [detect,correct,score,Bool.false_eq_true,if_false,if_true] at w
  rcases w with ⟨b,c⟩|⟨b,c⟩
  · exact abs_le.mpr ⟨by linarith,by linarith⟩
  · exfalso; linarith

theorem score_good {p : Point} {m t z x : ℝ} (d : tiny t)
    (s : |z-tau| ≤ t/10) (a : encodes p m t)
    (r : |1/2+base x+m| ≤ t/2) : correct z (score p x) := by
  have xx := abs_le.mp a.1
  have yy := abs_le.mp a.2
  have v := abs_le.mp s
  have t0 := d.1
  have q := abs_le.mp r
  unfold g at xx yy
  unfold tau at v
  simp only [correct,score,Bool.false_eq_true,if_false,if_true]
  constructor <;> linarith

theorem score_level {p : Point} {m t z : ℝ} (l : full m) (d : tiny t)
    (s : |z-tau| ≤ t/10) (a : encodes p m t) :
    correct z (score p (level m)) := by
  apply score_good d s a
  rw [(valid_level l).2,show 1/2+(-1/2-m)+m=(0:ℝ) by ring,abs_zero]
  linarith [d.1]

#print axioms zero_fails
#print axioms score_near
#print axioms score_good
end Duplex
