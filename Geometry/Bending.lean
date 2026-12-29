import Geometry.TaylorBase
/-! The quadratic coefficient and the error when substituting the linear
part in the next square. -/
namespace Mirror
noncomputable section
variable {d h p y r b x A : ℝ} {n : ℕ}
def curve (b r : ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 => r*curve b r k + b*r*(r^k)^2

theorem curve_bounds (s : 0 ≤ b) (l : 0 ≤ r) (u : r ≤ 1) (n : ℕ) :
    n*b*(r^n)^2 ≤ curve b r n ∧ curve b r n ≤ n*b := by
  induction n with
  | zero => simp [curve]
  | succ n ih =>
    rw [curve,Nat.cast_succ,pow_succ r n,mul_pow]
    have a : 0 ≤ (n:ℝ)*b*(r^n)^2 := by positivity
    have w : r^2 ≤ r := by nlinarith
    have j := pow_le_one₀ (n:=n) l u
    have q := mul_le_mul_of_nonneg_left ih.1 l
    have i := mul_le_mul_of_nonneg_left w a
    have k := mul_le_mul_of_nonneg_left w (mul_nonneg s (sq_nonneg (r^n)))
    have t := mul_le_mul_of_nonneg_left ih.2 l
    have m := mul_le_mul_of_nonneg_left u (mul_nonneg (Nat.cast_nonneg n) s)
    have g : r*(r^n)^2 ≤ 1 :=
      (mul_le_mul u (pow_le_one₀ (pow_nonneg l _) j) (sq_nonneg _) one_pos.le).trans (by norm_num)
    exact ⟨by linarith,by linarith [mul_le_mul_of_nonneg_left g s]⟩

theorem square_error (a : |x| ≤ 1/20) (c : |y| ≤ |x|)
    (s : 0 ≤ b) (l : 0 ≤ r) (u : r ≤ 1) (k : n*b ≤ 31/1000)
    (v : |y-r^n*x+curve b r n*x^2| ≤ n*(3*b)*|x|^3) :
    |y^2-(r^n*x)^2| ≤ |x|^3 := by
  have cp : 0 ≤ curve b r n := le_trans (by positivity) (curve_bounds s l u n).1
  have cx := (curve_bounds s l u n).2.trans k
  have tx : |r^n*x| ≤ |x| := by
    rw [abs_mul,abs_of_nonneg (pow_nonneg l _)]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (pow_le_one₀ (n:=n) l u) (abs_nonneg x)
  have f : |y+r^n*x| ≤ 2*|x| := by
    linarith [abs_add_le y (r^n*x)]
  have i : |y-r^n*x| ≤ (1/2)*|x|^2 := by
    obtain ⟨i,j⟩ := abs_le.mp v
    have t := mul_le_mul k a (abs_nonneg _) (by norm_num)
    have m := mul_le_mul_of_nonneg_right t (sq_nonneg x)
    have p := mul_le_mul_of_nonneg_right cx (sq_nonneg x)
    rw [show |x|^3=|x| * x^2 by rw [pow_succ',sq_abs]] at i j
    rw [sq_abs]
    exact abs_le.mpr ⟨by linarith [sq_nonneg x],
      by linarith [mul_nonneg cp (sq_nonneg x),sq_nonneg x]⟩
  rw [sq_sub_sq,abs_mul]
  linarith [mul_le_mul f i (abs_nonneg _) (by positivity)]

#print axioms square_error
end
end Mirror
