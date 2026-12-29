import Geometry.Independent
/-! A prescribed length and an explicit error budget. -/
namespace Mirror
noncomputable section
variable {d n q l : ℕ} {p : ℝ}
def turns (l : ℕ) := 100*(l+80)
def eta (d n : ℕ) := size d/(32*n)
def tol (d n : ℕ) := eta d n/(16*d)

theorem Tune.width (a : Tune d q p) : 2 ≤ d := Nat.ofNat_le_cast.mp a.atp.size

theorem Tune.positive (a : Tune d q p) (b : 1 ≤ n) :
    0 < eta d n ∧ 0 < tol d n ∧ eta d n ≤ 1/10000 := by
  have u : (1:ℝ) ≤ n := Nat.one_le_cast.mpr b
  have v := a.atp.dp
  have s := a.square.dp
  have t : (0:ℝ) < n := by linarith
  unfold tol eta
  exact ⟨by positivity,by positivity,(div_le_iff₀ (by positivity)).mpr
    (by linarith [a.square.dh])⟩

theorem Tune.product (a : Tune d q p) (b : 1 ≤ n) :
    32*n*eta d n = size d ∧ d*tol d n = eta d n/16 := by
  have u : (1:ℝ) ≤ n := Nat.one_le_cast.mpr b
  have t : (0:ℝ) < n := by linarith
  have v := a.atp.dp
  constructor
  · exact mul_div_cancel₀ _ (by positivity : (32:ℝ)*n≠0)
  unfold tol
  field_simp
  ring

theorem Tune.budget (a : Tune d q p) (b : 1 ≤ n) (m : n*d ≤ 2^l) :
    accuracy (turns l) ≤ tol d n := by
  have u : (n:ℝ)*d ≤ 2^l := by exact_mod_cast m
  have v : (J d:ℝ) ≤ 101*d := a.atp.scale.2.1
  have w := a.atp.dp
  have t : (0:ℝ) < n := Nat.cast_pos.mpr b
  have t0 : (1:ℝ) ≤ n := Nat.one_le_cast.mpr b
  have j : 1 ≤ (J d:ℝ) := a.atp.scale.1
  have j0 : (0:ℝ) < J d := by linarith
  have y : (d:ℝ) ≤ 2^l := by linarith [mul_le_mul_of_nonneg_right t0 w.le]
  have i : (J d:ℝ)*(n*d:ℝ) ≤ 101*(2^l:ℝ)^2 := by
    have r := mul_le_mul v u (by positivity) (by positivity)
    linarith [mul_le_mul_of_nonneg_right y (by positivity : (0:ℝ)≤2^l)]
  have e : (985/1000:ℝ)^100 ≤ 1/4 := by norm_num
  unfold accuracy turns
  rw [pow_mul]
  have g := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) e (l+80)) (by norm_num : (0:ℝ)≤1/10)
  apply g.trans
  rw [one_div,inv_pow,pow_add,show (4:ℝ)^l=((2:ℝ)^l)^2 by
    rw [← pow_mul,mul_comm,pow_mul]; norm_num]
  unfold tol eta size band
  have i0 : (0:ℝ)<2^l := by positivity
  field_simp
  apply one_div_le_one_div_of_le (by positivity)
  linarith only [i,sq_nonneg ((2:ℝ)^l)]

#print axioms Tune.budget
end
end Mirror
