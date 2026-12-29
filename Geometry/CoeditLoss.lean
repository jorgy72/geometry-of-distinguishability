import Geometry.Penalty
/-! A signed quantitative comparison in a neighborhood of the signal lanes. -/
open Real
noncomputable section
namespace Coedit

def mean (S L : ℝ) : ℝ := (tanh (S+L)+tanh (S-L))/2

theorem defect (S L : ℝ) :
    (tanh S-mean S L) * (cosh S ^ 2 + sinh L ^ 2)
      = tanh S * sinh L ^ 2 := by
  have u : tanh S * cosh S = sinh S := by
    rw [tanh_eq_sinh_div_cosh,div_mul_cancel₀ _ (cosh_pos _).ne']
  unfold mean
  linear_combination cosh S * u - Dials.sum_formula S L / 2

theorem loss {S L : ℝ} (a : 7/100 ≤ S) (b : S ≤ 26/100) (c : |L| ≤ 2/100) :
    L^2/50 ≤ tanh S-mean S L := by
  have lo : 6/100 ≤ tanh S := by
    have pos := Dials.tanh_pos (x:=7/100) (by norm_num)
    have w : 6/100 ≤ tanh (7/100) := by
      by_contra! k
      nlinarith only [k,pos,Dials.tanh_square_lower (7/100)]
    exact w.trans (Dials.increasing.monotone a)
  have small : ∀ t : ℝ, |t| ≤ 26/100 → cosh t ^ 2 ≤ 4/3 := by
    intro t h
    have j : tanh t ^ 2 ≤ (26/100:ℝ)^2 := by
      simpa only [sq_abs] using
        pow_le_pow_left₀ (abs_nonneg _) ((Dials.abs_contraction t).trans h) 2
    have w := mul_le_mul_of_nonneg_right j (show 0 ≤ 1+sinh t^2 by positivity)
    nlinarith only [w,Dials.tanh_sq t,cosh_sq_sub_sinh_sq t]
  have bs : cosh S ^ 2 + sinh L ^ 2 ≤ 3 := by
    have l := small L (by linarith)
    have s := small S (abs_le.mpr ⟨by linarith,b⟩)
    linarith only [l,s,cosh_sq_sub_sinh_sq L]
  have q : L ^ 2 ≤ sinh L ^ 2 := by
    have k := Dials.sinh_lower (abs_nonneg L)
    rw [← Real.abs_sinh] at k
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg L) k 2
  apply le_of_mul_le_mul_right _ (add_pos_of_pos_of_nonneg
    (pow_pos (cosh_pos S) 2) (sq_nonneg (sinh L)))
  rw [defect]
  linarith only [mul_le_mul_of_nonneg_left bs (sq_nonneg L),q,
    mul_le_mul_of_nonneg_right lo (sq_nonneg (sinh L))]

theorem loss_negative {S L : ℝ} (a : S ≤ -7/100) (b : -26/100 ≤ S)
    (c : |L| ≤ 2/100) : L^2/50 ≤ mean S L - tanh S := by
  have w := loss (S := -S) (by linarith) (by linarith) c
  unfold mean at w ⊢
  rw [show -S+L=-(S-L) by ring,show -S-L=-(S+L) by ring,
      tanh_neg,tanh_neg,tanh_neg] at w
  linarith
end Coedit
