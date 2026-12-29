import Geometry.Selector
/-! Robustness to perturbing a level. Labels are in decreasing physical
order because the plotted dial reverses orientation. -/
namespace Mirror
noncomputable section
open Real
variable {d n q : ℕ} {p x y z : ℝ} {w : List Bool} {R : Row d n}
    {j k : Fin n} {E : Fin n → ℝ}

theorem Tune.dial_diff (a : Tune d q p) (x y : ℝ) :
    |dial d x-dial d y| ≤ 2*|x-y| := by
  have g := Dials.contraction (H d*y) (H d*x)
  rw [← mul_sub,abs_mul,abs_of_pos a.atp.hp,abs_sub_comm y x] at g
  unfold dial
  rw [sub_sub_sub_cancel_left]
  exact g.trans (mul_le_mul_of_nonneg_right (by linarith [a.atp.ceiling]) (abs_nonneg _))

theorem Tune.decreasing (a : Tune d q p) (b : 1 ≤ n)
    (m : ∀ j, dial d (E j)=label d j) (t : j < k) :
    E k+4*eta d n ≤ E j := by
  have h := (a.positive b).1
  have g := next_label (i:=j) (k:=k) h t
  rw [← m j,← m k] at g
  have u : E k ≤ E j := by
    by_contra! e
    have v := Dials.increasing (mul_lt_mul_of_pos_left e a.atp.hp)
    unfold dial at g
    linarith
  have z := a.dial_diff (E k) (E j)
  rw [abs_of_nonpos (sub_nonpos.mpr u)] at z
  linarith [(abs_le.mp z).2]

theorem near_label (a : 0 < eta d n) (t : |y-label d j| ≤ eta d n/2) :
    closest d y j := by
  intro k
  obtain ⟨l,u⟩ := abs_le.mp t
  rcases lt_trichotomy k j with v|v|v
  · linarith [next_label (i:=k) (k:=j) a v,le_abs_self (y-label d k)]
  · subst k; exact le_rfl
  linarith [next_label (i:=j) (k:=k) a v,neg_le_abs (y-label d k)]

theorem Tune.around (a : Tune d q p) (b : 1 ≤ n) (r : Fits q R w)
    (t : guard d q n z) (m : dial d y=label d j) (v : |x-y| ≤ eta d n/4) :
    (response d q w x z ↔ member R j) ∧ (directedWrite d q w x z ↔ member R j) := by
  have e : |dial d x-label d j| ≤ eta d n/2 := by
    rw [← m]
    linarith [a.dial_diff x y]
  have s := a.decoded b r t (x:=x) (near_label (a.positive b).1 e)
  have u : member R j → directedWrite d q w x z := fun h => a.encodes b r t h e
  exact ⟨⟨s,fun h => directedWrite_response (u h)⟩,⟨fun h => s (directedWrite_response h),u⟩⟩

#print axioms Tune.around
end
end Mirror
