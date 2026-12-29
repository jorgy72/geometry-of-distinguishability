import Geometry.Dial
/-! Scaling the margin, a stable common label for each column. -/
namespace Mirror
noncomputable section
open Real
variable {d n q : ℕ} {p x z : ℝ} {w : List Bool} {R : Row d n}

def margin (d q n : ℕ) := weight d q*eta d n/8
def guard (d q n : ℕ) (z : ℝ) := |z-1/10| ≤ margin d q n

theorem Tune.margin (a : Tune d q p) (b : 1 ≤ n) :
    0 < Mirror.margin d q n ∧ Mirror.margin d q n ≤ 1/100 := by
  have x := a.weight0.1
  have j := mul_le_mul_of_nonneg_left ((a.relative b).trans a.price0) x.le
  have m := (a.positive b).1
  unfold Mirror.margin
  exact ⟨by positivity,by linarith [a.weight0.2]⟩

theorem Tune.scale_back (a : Tune d q p) (t : guard d q n z) :
    |z/weight d q-price d q| ≤ eta d n/8 := by
  have g := a.weight0.1
  have k := abs_le.mp t
  unfold Mirror.margin at k
  apply abs_le.mpr
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ g]
    linarith [a.weight0.2,k.1]
  rw [sub_le_iff_le_add,div_le_iff₀ g]
  linarith [a.weight0.2,k.2]

theorem Tune.approve (a : Tune d q p) {m : Change d} :
    correct z (logit d q w m) ↔ correct (z/weight d q) (raw d w m) := by
  have t := a.weight0.1
  simp only [correct,logit]
  rw [div_le_iff₀ t,← neg_div,le_div_iff₀ t]
  constructor <;> intro e <;> constructor <;> linarith [e.1,e.2]

theorem Tune.reject (a : Tune d q p) {m : Change d}
    (t : detect z (logit d q w m)) : detect (z/weight d q) (raw d w m) := by
  rcases t with t|r
  · exact Or.inl (a.approve.mp t)
  right
  rw [← neg_div,le_div_iff₀ a.weight0.1,div_le_iff₀ a.weight0.1]
  simp only [logit] at r
  constructor <;> linarith [r.1,r.2]

theorem Tune.label_range (a : Tune d q p) (b : 1 ≤ n) (j : Fin n) :
    0 ≤ label d j ∧ label d j ≤ 1/100 := by
  have y : (j.val:ℝ)+1 ≤ n := by exact_mod_cast (show j.val+1≤n from j.isLt)
  have r := (a.positive b).1
  unfold label
  exact ⟨by positivity,by
    linarith [mul_le_mul_of_nonneg_right y r.le,(a.product b).1,a.square.dh]⟩

theorem Tune.setting (a : Tune d q p) (b : 1 ≤ n) (j : Fin n) :
    ∃ x : ℝ, |x| ≤ 1 ∧ dial d x = label d j := by
  obtain ⟨l,u⟩ := a.label_range b j
  have c : Continuous (dial d) := continuous_const.sub
    (Dials.cont.comp (continuous_const.mul continuous_id'))
  have f : 3/5 ≤ tanh (H d) := by
    have y := Dials.tanh_pos (show (0:ℝ)<1 by norm_num)
    have k := Dials.tanh_square_lower 1
    have z : 3/5 ≤ tanh 1 := by norm_num at k; nlinarith
    exact z.trans (Dials.increasing.monotone a.atp.one)
  have r : dial d 1 ≤ label d j := by unfold dial; rw [mul_one]; linarith
  have t : label d j ≤ dial d (-1) := by unfold dial; rw [mul_neg_one,tanh_neg]; linarith
  obtain ⟨x,i,h⟩ := intermediate_value_Icc' (show (-1:ℝ)≤1 by norm_num)
    c.continuousOn (show label d j ∈ Set.Icc _ _ from ⟨r,t⟩)
  exact ⟨x,abs_le.mpr i,h⟩

#print axioms Tune.setting
end
end Mirror
