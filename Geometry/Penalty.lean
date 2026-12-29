import Geometry.Sigmoid
import Mathlib.Tactic.LinearCombination
open Real
noncomputable section
namespace Dials

def cost (z : ℝ) : ℝ :=
  2*tanh (1/4)-tanh (1/4+z/64)-tanh (1/4-z/64)

@[simp] theorem cost_zero : cost 0 = 0 := by
  simp only [cost,zero_div,add_zero,sub_zero]
  ring

theorem sum_formula (a h : ℝ) :
    (tanh (a+h) + tanh (a-h)) * (cosh a^2 + sinh h^2)
       = 2 * sinh a * cosh a := by
  have hp : cosh (a+h)*cosh (a-h) = cosh a^2 + sinh h^2 := by
    rw [cosh_add,cosh_sub]
    have ca : cosh a^2 = 1+sinh a^2 := by linarith [cosh_sq_sub_sinh_sq a]
    have ch : cosh h^2 = 1+sinh h^2 := by linarith [cosh_sq_sub_sinh_sq h]
    calc
      _ = cosh a^2*cosh h^2-sinh a^2*sinh h^2 := by ring
      _ = _ := by rw [ca,ch]; ring
  rw [← hp,tanh_eq_sinh_div_cosh,tanh_eq_sinh_div_cosh]
  have n := (cosh_pos (a+h)).ne'
  have m := (cosh_pos (a-h)).ne'
  field_simp
  rw [sinh_add,sinh_sub,cosh_add,cosh_sub]
  have ch : cosh h^2 = 1+sinh h^2 := by linarith [cosh_sq_sub_sinh_sq h]
  linear_combination 2 * sinh a * cosh a * ch

theorem cost_formula (z : ℝ) :
    cost z * (cosh (1/4)^2 + sinh (z/64)^2) =
      2 * tanh (1/4) * sinh (z/64)^2 := by
  have u : tanh (1/4)*cosh (1/4)=sinh (1/4) := by
    rw [tanh_eq_sinh_div_cosh,div_mul_cancel₀ _ (cosh_pos _).ne']
  unfold cost
  linear_combination 2 * cosh (1/4) * u - sum_formula (1/4) (z/64)

theorem cost_nonneg (z : ℝ) : 0 ≤ cost z := by
  have t := tanh_pos (x:=1/4) (by norm_num)
  have p : 0 < cosh (1/4)^2+sinh (z/64)^2 :=
    add_pos_of_pos_of_nonneg (pow_pos (cosh_pos _) _) (sq_nonneg _)
  apply nonneg_of_mul_nonneg_left _ p
  rw [cost_formula]
  positivity

theorem cut : 1/5 ≤ tanh (1/4) ∧ tanh (1/4) ≤ 1/4 ∧ cosh (1/4)^2 ≤ 4/3 := by
  have s := tanh_pos (x:=1/4) (by norm_num)
  have u : tanh (1/4) ≤ 1/4 := by
    have q := abs_contraction (1/4)
    rw [abs_of_pos s,abs_of_pos (by norm_num : (0:ℝ)<1/4)] at q
    exact q
  refine ⟨?_,u,?_⟩
  · nlinarith [tanh_square_lower (1/4)]
  · have p : tanh (1/4)^2 ≤ 1/16 := by nlinarith
    have b := mul_le_mul_of_nonneg_right p (show 0 ≤ 1+sinh (1/4)^2 by positivity)
    nlinarith [tanh_sq (1/4),cosh_sq_sub_sinh_sq (1/4)]

theorem cost_upper (z : ℝ) : cost z ≤ z^2 / 8192 := by
  let x := z/64
  have q : tanh x^2 ≤ x^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_contraction x) 2
  have hi : cost z*(1+sinh x^2) ≤ (1/2)*tanh x^2*(1+sinh x^2) := by
    rw [mul_assoc,tanh_sq]
    have a : 1 ≤ cosh (1/4)^2 := by nlinarith [one_le_cosh (1/4)]
    have b := mul_le_mul_of_nonneg_left (add_le_add_left a (sinh x^2)) (cost_nonneg z)
    have d := mul_le_mul_of_nonneg_right cut.2.1 (sq_nonneg (sinh x))
    have f := cost_formula z
    change _ * (cosh (1/4)^2 + sinh x^2) = 2 * tanh (1/4) * sinh x^2 at f
    linarith
  have r := le_of_mul_le_mul_right hi (show 0 < 1+sinh x^2 by positivity)
  unfold x at r q
  linarith only [r,q]

theorem cost_lower (z : ℝ) (hz : |z| ≤ 2) : z^2 / 16384 ≤ cost z := by
  let x := z/64
  have t : x^2 ≤ 1/10 := by
    have s := abs_le.mp hz
    unfold x
    nlinarith
  have hi : (3/10)*tanh x^2*(1+sinh x^2) ≤ cost z*(1+sinh x^2) := by
    rw [mul_assoc,tanh_sq]
    have a : cosh (1/4)^2+sinh x^2 ≤ (4/3)*(1+sinh x^2) := by
      linarith [cut.2.2,sq_nonneg (sinh x)]
    have b := mul_le_mul_of_nonneg_left a (cost_nonneg z)
    have d := mul_le_mul_of_nonneg_right cut.1 (sq_nonneg (sinh x))
    have f := cost_formula z
    change _ * (cosh (1/4)^2 + sinh x^2) = 2 * tanh (1/4) * sinh x^2 at f
    linarith only [f,b,d]
  have r := le_of_mul_le_mul_right hi (show 0 < 1+sinh x^2 by positivity)
  have e := mul_le_mul_of_nonneg_right t (sq_nonneg (tanh x))
  have q : x^2/4 ≤ cost z := by
    nlinarith only [r,e,tanh_square_lower x,sq_nonneg x]
  unfold x at q
  linarith only [q]

#print axioms cost_formula
#print axioms cost_upper
#print axioms cost_lower
end Dials
