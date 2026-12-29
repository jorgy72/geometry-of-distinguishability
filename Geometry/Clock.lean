import Geometry.Sigmoid
/-! A uniform geometric lower bound with an elementary square estimate. -/
open Real
noncomputable section
namespace Dials

def rate : ℝ := 7/8

def clock : ℕ → ℝ
| 0 => tanh 1
| m+1 => tanh (rate * clock m)

theorem rate_pos : 0 < rate := by norm_num [rate]
theorem rate_lt : rate < 1 := by norm_num [rate]

theorem tick (m : ℕ) : 0 < clock m ∧ clock m ≤ rate^m := by
  induction m with
  | zero =>
    rw [clock,pow_zero]
    exact ⟨tanh_pos one_pos,(abs_lt.mp (tanh_small 1)).2.le⟩
  | succ m ih =>
    rw [clock,pow_succ']
    have p := mul_pos rate_pos ih.1
    refine ⟨tanh_pos p, ?_⟩
    apply le_trans (le_abs_self _)
    apply le_trans (abs_contraction _)
    rw [abs_of_pos p]
    exact mul_le_mul_of_nonneg_left ih.2 rate_pos.le

theorem tick_sq (m : ℕ) :
    (rate^m)^2 ≤ (6 - 4 * (rate^m)^2) * clock m ^ 2 := by
  induction m with
  | zero =>
    rw [clock,pow_zero]
    nlinarith [tanh_square_lower 1]
  | succ m ih =>
    rw [pow_succ' rate m,clock]
    let z := rate * clock m
    let p := rate * rate ^ m
    change p ^ 2 ≤ (6-4*p^2)*(tanh z)^2
    have h : p^2 * (1+z^2) ≤ (6 - 4*p^2) * z^2 := by
      have hp := mul_nonneg (sq_nonneg (rate^m)) (sq_nonneg (clock m))
      unfold p z rate
      unfold rate at ih hp
      nlinarith only [ih,hp]
    have p0 := pow_le_one₀ rate_pos.le rate_lt.le (n:=m)
    have p1 : p ≤ 1 := mul_le_one₀ rate_lt.le (pow_nonneg rate_pos.le _) p0
    have p2 : 0 < p := mul_pos rate_pos (pow_pos rate_pos _)
    have h0 : 0 ≤ 6-4*p^2 := by nlinarith
    apply le_of_mul_le_mul_right _ (show 0 < 1+z^2 by positivity)
    refine le_trans h ?_
    have b := mul_le_mul_of_nonneg_left (tanh_square_lower z) h0
    linarith only [b]

theorem clock_bounds (m : ℕ) : rate^m / 3 < clock m ∧ clock m ≤ rate^m := by
  obtain ⟨t,u⟩ := tick m
  refine ⟨?_,u⟩
  have p := pow_pos rate_pos m
  have v := tick_sq m
  have w : (rate^m)^2 ≤ 6 * clock m^2 := by
    nlinarith only [v,mul_nonneg (sq_nonneg (rate^m)) (sq_nonneg (clock m))]
  by_contra! h
  nlinarith [mul_le_mul_of_nonneg_right h t.le, mul_le_mul_of_nonneg_right h p.le]

def memory : ℕ → ℝ
| 0 => tanh (-2)
| m+1 => tanh (2 * memory m)

theorem strong : 9/10 < tanh (9/5) := by
  have a := sinh_lower (x:=9/10) (by norm_num)
  have b : 4/3 ≤ cosh (9/10) := by
    nlinarith [cosh_sq_sub_sinh_sq (9/10),cosh_pos (9/10)]
  have c : 12/5 ≤ sinh (9/5) := by
    rw [show (9:ℝ)/5=9/10+9/10 by norm_num,Real.sinh_add]
    nlinarith [mul_le_mul a b (by norm_num) (by positivity)]
  have t : 0 < tanh (9/5) := tanh_pos (by norm_num)
  by_contra! q
  have r : tanh (9/5)^2 ≤ 81/100 := by nlinarith
  have s := mul_le_mul_of_nonneg_right r (show 0 ≤ 1 + sinh (9/5)^2 by positivity)
  nlinarith [tanh_sq (9/5)]

theorem memory_bound (m : ℕ) : memory m < -9/10 := by
  have t : tanh (-(9/5)) < -9/10 := by
    rw [tanh_neg]
    linarith [strong]
  induction m with
  | zero => exact (increasing (show (-2:ℝ) < -(9/5) by norm_num)).trans t
  | succ m ih =>
    rw [memory]
    exact (increasing (show 2 * memory m < -(9/5) by linarith)).trans t

#print axioms clock_bounds
#print axioms memory_bound
end Dials
