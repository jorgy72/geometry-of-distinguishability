import Geometry.ReadLevel
/-! End-to-end semantics for simultaneous edits of a three-coordinate trajectory.
The two-phase signal history is Duplex.run (newest symbol first). The third
coordinate is zero throughout the cue and history. At the last letter it
receives the signed challenge amplitude, so its output is tanh t.
-/
open Real
noncomputable section
namespace Coedit
variable {n l : ℕ}

structure Edit where
  A : Option ℝ
  B : Option ℝ
  Z : Option ℝ

def charge : Option ℝ → ℕ
  | none => 0
  | some _ => 1

def Edit.cost (a : Edit) := charge a.A + charge a.B + charge a.Z

def Legal (L : Set ℝ) : Option ℝ → Prop
  | none => True
  | some x => x ∈ L ∧ |x| ≤ 1

def Edit.allowed (a : Edit) (L : Set ℝ) := Legal L a.A ∧ Legal L a.B ∧ Legal L a.Z
def Edit.writes (a : Edit) (x : ℝ) := a.A=some x ∨ a.B=some x ∨ a.Z=some x

def after (scaled : ℝ) : Option ℝ → ℝ
  | none => scaled
  | some x => Duplex.h*x

def test (w : List Bool) (e : Edit) (t : ℝ) (c : Bool) :=
  score (after (sideA w c) e.A) (after (sideB w c) e.B)
    (Duplex.h * e.Z.getD 0) t

def gain : ℝ := (1/10)/g
def response (w : List Bool) (e : Edit) (t : ℝ) (c : Bool) :=
  gain * test w e t c

def right (w : List Bool) (e : Edit) (t z : ℝ) :=
  (t = T ∧ z ≤ response w e t true ∧ response w e t false ≤ -z) ∨
  (t = -T ∧ response w e t true ≤ -z ∧ z ≤ response w e t false)

def InRange (l : ℕ) (z : ℝ) := |z-1/10| ≤ noise l/4

theorem gainPositive : 0 < gain := div_pos (by norm_num) gpos

theorem scaled {z : ℝ} (a : InRange l z) :
    g-noise l ≤ z/gain ∧ z/gain ≤ g+noise l := by
  have h : 1/4 ≤ gain := (le_div_iff₀ gpos).mpr (by linarith [gbounds.2])
  have q : g * gain = 1/10 := mul_div_cancel₀ _ gpos.ne'
  have e := abs_le.mp a
  have m := mul_le_mul_of_nonneg_left h (noiseLaw l).1.le
  rw [le_div_iff₀ gainPositive,div_le_iff₀ gainPositive]
  constructor <;> linarith

theorem scaledCross {w : List Bool} {e : Edit} {z t : ℝ}
    (a : Cross z (response w e t true) (response w e t false)) :
    Cross (z/gain) (test w e t true) (test w e t false) := by
  unfold Cross response at *
  simp only [← neg_div,div_le_iff₀ gainPositive, le_div_iff₀ gainPositive]
  simpa only [mul_comm gain] using a

theorem byA {p q x z t s : ℝ} {c : Slot n} {L : Set ℝ}
    {u : Option ℝ} (r : Fits l c p q) (h : n ≤ 2^l) (hx : x ∈ L ∧ |x| ≤ 1)
    (hz : Legal L u) (a : Turn t) (k : g-noise l ≤ s)
    (v : Cross s (score p (Duplex.h*x) (Duplex.h*u.getD 0) t)
      (score q (Duplex.h*x) (Duplex.h*u.getD 0) t)) (aux : z=u.getD 0) :
    charge u = 1 ∧ z ≠ 0 ∧ ∃ i, decode n l x = some i ∧ c.has i := by
  have e : |u.getD 0| ≤ 1 := by
    cases u with
    | none => simp
    | some y => exact hz.2
  have m := r.read h hx.2 e a k v
  refine ⟨?_,aux.symm ▸ m⟩
  cases u with
  | none => exact (m.1 rfl).elim
  | some _ => rfl

def RowHas (a b : Slot n) (i : Fin n) := a.has i ∨ b.has i

def Sound (l : ℕ) (a b : Slot n) (w : List Bool) (z : ℝ) :=
  ∀ (L : Set ℝ) (e : Edit) (t : ℝ), e.allowed L → Turn t →
    Cross z (response w e t true) (response w e t false) →
    e.cost = 2 ∧ ∃ x ∈ L, e.writes x ∧ ∃ i, decode n l x = some i ∧ RowHas a b i

theorem sound {a b : Slot n} {w : List Bool} {z : ℝ} (h : n ≤ 2^l)
    (r : Fits l a (sideA w true) (sideA w false))
    (s : Fits l b (sideB w true) (sideB w false))
    (k : InRange l z) : Sound l a b w z := by
  rintro L ⟨x,y,u⟩ t ⟨hx,hy,hz⟩ a0 cross
  have d := scaledCross cross
  have j := (scaled k).1
  have e : |u.getD 0| ≤ 1 := by
    cases u with
    | none => simp
    | some _ => exact hz.2
  simp only [test] at d
  cases x with
  | none =>
    cases y with
    | none =>
      exact (twoNatural (r.near h) (s.near h) (smallH e) a0
        (by linarith [(noiseLaw l).2]) d).elim
    | some y =>
      obtain ⟨one,_,i,di,hi⟩ := byA r h hy hz a0 j d rfl
      refine ⟨?_,y,hy.1,Or.inr (Or.inl rfl),i,di,Or.inl hi⟩
      change 0+1+charge u=2
      rw [one]
  | some x =>
    cases y with
    | none =>
      have flip := d.flip
      simp only [after,score_swap (Duplex.h*x), neg_neg] at flip
      obtain ⟨one,_,i,di,hi⟩ := byA s h hx hz a0.neg j flip rfl
      refine ⟨?_,x,hx.1,Or.inl rfl,i,di,Or.inr hi⟩
      change 1+0+charge u=2
      rw [one]
    | some y =>
      simp only [after,Cross] at d
      have g0 := gpos
      have e1 := (noiseLaw l).2
      rcases d with ⟨d₁,d₂⟩|⟨d₁,d₂⟩ <;> exfalso <;> linarith [gbounds.1]

def press (y : Bool) (x : ℝ) : Edit :=
  if y then ⟨none,some x,some x⟩ else ⟨some x,none,some x⟩

def shift (y : Bool) := if y then T else -T

def Complete (l : ℕ) (a b : Slot n) (w : List Bool) (z : ℝ) :=
  ∀ (L : Set ℝ) (x : ℝ) (i : Fin n), x ∈ L → Names l i x → RowHas a b i →
    ∃ y : Bool, (press y x).allowed L ∧ (press y x).cost = 2 ∧
      right w (press y x) (shift y) z

theorem unscale {z f j : ℝ} (r : z/gain ≤ f ∧ j ≤ -(z/gain)) :
    z ≤ gain*f ∧ gain*j ≤ -z := by
  rw [← neg_div,div_le_iff₀ gainPositive,le_div_iff₀ gainPositive] at r
  simpa only [mul_comm gain] using r

theorem complete {a b : Slot n} {w : List Bool} {z : ℝ} (h : n ≤ 2^l)
    (r : Fits l a (sideA w true) (sideA w false))
    (s : Fits l b (sideB w true) (sideB w false))
    (k : InRange l z) : Complete l a b w z := by
  intro L x i hx hn j
  have m : Legal L (some x) := ⟨hx,hn.small h⟩
  rcases j with ja|jb
  · refine ⟨true,⟨trivial,m,m⟩,rfl,Or.inl ⟨rfl,?_⟩⟩
    exact unscale (r.supply h hn ja (scaled k).2)
  · refine ⟨false,⟨m,trivial,m⟩,rfl,Or.inr ⟨rfl,?_⟩⟩
    have u := unscale (s.supply h hn jb (scaled k).2)
    change gain * score (Duplex.h*x) (sideB w true) (Duplex.h*x) (-T) ≤ -z ∧
      z ≤ gain * score (Duplex.h*x) (sideB w false) (Duplex.h*x) (-T)
    rw [score_swap, score_swap (Duplex.h*x) (sideB w false),neg_neg]
    constructor <;> linarith [u.1,u.2]

theorem threeUnits (h : n ≤ 2^l) (a b : Slot n) :
    ∃ w : List Bool, w.length = 28*(l+54) ∧
      ∀ z : ℝ, |z-1/10| ≤ 1/(4000000000000000*2^l) →
        Sound l a b w z ∧ Complete l a b w z := by
  obtain ⟨w,len,r,s⟩ := words a b h
  refine ⟨w,by rw [len,blocks];ring,?_⟩
  intro z hz
  have k : InRange l z := by
    unfold InRange noise mesh
    rw [show (1:ℝ)/(10000000000*2^l)/100000/4 =
      1/(4000000000000000*2^l) by ring]
    exact hz
  exact ⟨sound h r s k,complete h r s k⟩

end Coedit
