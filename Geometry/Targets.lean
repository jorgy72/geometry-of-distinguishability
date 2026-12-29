import Geometry.Clamp
import Geometry.Streams
/-! Uniform scales and encoding real graph labels by binary inputs. -/
open Real Finset
noncomputable section
namespace Dials.Edge

variable {n : ℕ}
def steps (l : ℕ) := 8*(l+5)
def rad (l : ℕ) := rate^(steps l)
def stepSize (l : ℕ) : ℝ := 1/(32*2^l)
def center (l : ℕ) (j : Fin n) : ℝ := 1/8 + (j.val+1:ℝ)*stepSize l
def eps (l : ℕ) : ℝ := rate^(2*steps l+1)/4294967296

theorem rad0 (l : ℕ) : 0 < rad l := pow_pos rate_pos _
theorem step0 (l : ℕ) : 0 < stepSize l := by unfold stepSize; positivity

theorem scales (l : ℕ) :
    rad l ≤ stepSize l ∧ (3/4:ℝ)^steps l ≤ rad l/256 ∧ stepSize l ≤ 1/32 := by
  have b : (3/4:ℝ)^steps l ≤ rad l/256 := by
    have h : (6/7:ℝ)^steps l ≤ 1/256 := by
      have t : 40 ≤ steps l := by unfold steps; omega
      apply le_trans (pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤6/7)
        (by norm_num : (6:ℝ)/7≤1) t)
      norm_num
    have a := mul_le_mul_of_nonneg_right h (rad0 l).le
    change _ * rate^steps l ≤ _ at a
    rw [← mul_pow,show (6:ℝ)/7*rate=3/4 by norm_num [rate]] at a
    linarith
  have c : stepSize l ≤ 1/32 := by
    unfold stepSize
    exact one_div_le_one_div_of_le (by norm_num) (by
      nlinarith [one_le_pow₀ (show (1:ℝ)≤2 by norm_num) (n:=l)])
  refine ⟨?_,b,c⟩
  unfold stepSize rad steps
  rw [pow_mul]
  have d : rate ^ 8 ≤ 1/(2:ℝ) := by norm_num [rate]
  apply le_trans (pow_le_pow_left₀ (pow_nonneg rate_pos.le _) d (l+5))
  rw [one_div,inv_pow,pow_add]
  norm_num [div_eq_mul_inv,mul_comm]

theorem center_bounds {l : ℕ} (h : n ≤ 2^l) (j : Fin n) :
    1/8 ≤ center l j ∧ center l j ≤ 5/32 := by
  have a := step0 l
  have u : (j.val:ℝ)+1 ≤ 2^l := by exact_mod_cast (show j.val+1 ≤ 2^l by omega)
  have m := mul_le_mul_of_nonneg_right u a.le
  have eq : 2^l * stepSize l = (1:ℝ)/32 := by unfold stepSize; field_simp; ring
  unfold center
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  · linarith only [m,eq]

theorem apart {l : ℕ} {i j : Fin n} (h : i < j) :
    center l i + rad l ≤ center l j := by
  have u : (i.val:ℝ)+1 ≤ j.val := by
    exact_mod_cast (show i.val+1 ≤ j.val from h)
  unfold center
  nlinarith only [(scales l).1,mul_le_mul_of_nonneg_right u (step0 l).le]

theorem decode {l : ℕ} {x : ℝ} {i j : Fin n}
    (p : |x+center l i| ≤ rad l/8) (q : |x+center l j| ≤ rad l/8) : i=j := by
  rcases lt_trichotomy i j with a|a|a
  · linarith [(abs_le.mp p).1,(abs_le.mp q).2,apart (l:=l) a,rad0 l]
  · exact a
  · linarith [(abs_le.mp p).2,(abs_le.mp q).1,apart (l:=l) a,rad0 l]

def close (l : ℕ) (a : ℝ) (j : Fin n) := |a-center l j| ≤ rad l/256

theorem close_bounds {l : ℕ} {j : Fin n} {a : ℝ} (h : n ≤ 2^l)
    (p : close l a j) : 1/10 ≤ a ∧ |a| ≤ 1 := by
  have sc := (scales l).1.trans (scales l).2.2
  have b := center_bounds h j
  unfold close at p
  rw [abs_le] at p ⊢
  exact ⟨by linarith,by constructor <;> linarith⟩

def approx (l : ℕ) (i j : Fin n) (w : List Bool) :=
  w.length=2*steps l ∧ close l (history (3/4) (1/8) w).1 i ∧
    close l (history (3/4) (1/8) w).2 j

theorem represent {l : ℕ} (h : n ≤ 2^l) (i j : Fin n) :
    ∃ w : List Bool, approx l i j w := by
  obtain ⟨a,b⟩ := center_bounds h i
  obtain ⟨c,d⟩ := center_bounds h j
  obtain ⟨w,eq,p,q⟩ := reach (steps l) (by linarith : 0≤center l i) b
    (by linarith : 0≤center l j) d
  have t := (scales l).2.1
  have u := rad0 l
  exact ⟨w,eq,p.trans (by linarith),q.trans (by linarith)⟩

theorem eps_identity (l : ℕ) : rate^(2*steps l+1) = (7/8)*rad l^2 := by
  rw [pow_succ' rate (2*steps l),Nat.mul_comm 2,pow_mul]; rfl

theorem eps0 (l : ℕ) : 0 < eps l := by
  unfold eps
  rw [eps_identity]
  have r := rad0 l
  positivity

theorem safety {l : ℕ} {z : ℝ} (hz : |z-tau| ≤ eps l) :
    0 < z ∧ z ≤ 7/10 ∧ tau + scale - z < 1/8388608 ∧
    rad l^2/134217728 ≤ tau + scale*clock (2*steps l+1)-z ∧
    tau + scale*clock (2*steps l+1)-z ≤ rad l^2/8388608 := by
  have p := (scales l).1.trans (scales l).2.2
  have r := rad0 l
  have b : rad l^2 ≤ 1 := by nlinarith
  have m := clock_bounds (2*steps l+1)
  rw [eps_identity] at m
  unfold eps at hz
  rw [abs_le,eps_identity] at hz
  unfold tau at hz ⊢
  unfold scale
  have v := sq_nonneg (rad l)
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

theorem value_near {l : ℕ} {a x : ℝ} {j : Fin n} (h : close l a j)
    (ha : |a|≤1) (hx : |x|≤1) (v : cost (x+a) ≤ rad l^2/8388608) :
    |x + center l j| ≤ rad l/8 := by
  have u := cost_lower (x+a) ((abs_add_le _ _).trans (by linarith))
  have t : |x+a| ≤ rad l/16 := by
    by_contra! e
    have r := rad0 l
    nlinarith [sq_abs (x+a)]
  unfold close at h
  rw [abs_le] at t h ⊢
  constructor <;> linarith [rad0 l]

theorem value_good {l : ℕ} {a : ℝ} {j : Fin n} (h : close l a j) :
    cost (a + -center l j) ≤ rad l^2 /134217728 := by
  unfold close at h
  rw [← sub_eq_add_neg]
  have v := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at v
  nlinarith only [v,cost_upper (a-center l j),sq_nonneg (rad l)]

#print axioms decode
#print axioms represent
#print axioms safety
end Dials.Edge
