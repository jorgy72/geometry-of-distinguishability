import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
  Real tanh estimates and centered difference bound.
  The contraction proof uses a derivative. The gap bound is algebraic.
-/
open Real
noncomputable section
namespace Dials

theorem deriv_at (x : ℝ) :
    HasDerivAt tanh (1 / cosh x ^ 2) x := by
  have h := (hasDerivAt_sinh x).div (hasDerivAt_cosh x) (cosh_pos x).ne'
  rw [← sq (cosh x),← sq (sinh x),cosh_sq_sub_sinh_sq] at h
  have eq : tanh = sinh / cosh := funext tanh_eq_sinh_div_cosh
  rw [eq]
  exact h

theorem increasing : StrictMono tanh := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(deriv_at x).deriv]
  exact div_pos one_pos (pow_pos (cosh_pos x) _)

theorem cont : Continuous tanh :=
  continuous_iff_continuousAt.mpr fun x => (deriv_at x).continuousAt

theorem contraction (x y : ℝ) : |tanh x - tanh y| ≤ |x-y| := by
  have h : ∀ z ∈ (Set.univ : Set ℝ), HasDerivWithinAt tanh (1 / cosh z ^ 2) Set.univ z :=
    fun z _ => (deriv_at z).hasDerivWithinAt
  have b : ∀ z ∈ (Set.univ : Set ℝ), ‖1 / cosh z ^ 2‖ ≤ (1 : ℝ) := by
    intro z _
    have p : 0 < cosh z ^ 2 := pow_pos (cosh_pos z) _
    rw [Real.norm_eq_abs,abs_of_pos (one_div_pos.mpr p)]
    exact (div_le_iff₀ p).mpr (by nlinarith [one_le_cosh z])
  simpa only [Real.norm_eq_abs,one_mul] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le h b convex_univ
      (Set.mem_univ y) (Set.mem_univ x)

theorem abs_contraction (x : ℝ) : |tanh x| ≤ |x| := by
  simpa only [Real.tanh_zero,sub_zero] using contraction x 0

theorem abs_tanh (x : ℝ) : |tanh x| = tanh |x| := by
  have m := increasing.monotone
  rcases le_total 0 x with h|h
  · have p := m h
    rw [tanh_zero] at p
    rw [abs_of_nonneg h,abs_of_nonneg p]
  · have p := m h
    rw [tanh_zero] at p
    rw [abs_of_nonpos h,abs_of_nonpos p,Real.tanh_neg]

theorem tanh_pos {x : ℝ} (h : 0 < x) : 0 < tanh x := by
  simpa only [tanh_zero] using increasing h

theorem tanh_sq (x : ℝ) :
    tanh x ^ 2 * (1 + sinh x ^ 2) = sinh x ^ 2 := by
  rw [tanh_eq_sinh_div_cosh,div_pow,show 1+sinh x^2=cosh x^2 by
    linarith [cosh_sq_sub_sinh_sq x]]
  exact div_mul_cancel₀ _ (pow_pos (cosh_pos x) _).ne'

theorem tanh_small (x : ℝ) : |tanh x| < 1 := by
  have t : tanh x ^ 2 < 1 := by
    by_contra! h
    have q := mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (sinh x))
    nlinarith [tanh_sq x]
  exact abs_lt.mpr ⟨by nlinarith [sq_nonneg (tanh x+1)],by nlinarith [sq_nonneg (tanh x-1)]⟩

theorem sinh_lower {x : ℝ} (hx : 0 ≤ x) : x ≤ sinh x := by
  have d : ∀ z : ℝ, HasDerivAt (fun t : ℝ => sinh t - t) (cosh z-1) z :=
    fun z => (hasDerivAt_sinh z).sub (hasDerivAt_id' z)
  have L := monotone_of_deriv_nonneg (f:=fun t : ℝ => sinh t - t)
    (fun z => (d z).differentiableAt)
    (fun z => by rw [(d z).deriv]; exact sub_nonneg.mpr (one_le_cosh z))
  have e := L hx
  simpa only [sinh_zero,sub_zero,sub_nonneg] using e

theorem tanh_square_lower (x : ℝ) :
    x ^ 2 ≤ (1 + x ^ 2) * tanh x ^ 2 := by
  have h := sinh_lower (abs_nonneg x)
  rw [← Real.abs_sinh] at h
  have s : x^2 ≤ sinh x^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) h 2
  have u : tanh x^2 ≤ 1 := by
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀
      (abs_nonneg (tanh x)) (tanh_small x).le 2
  nlinarith [mul_nonneg (sub_nonneg.mpr s) (sub_nonneg.mpr u),tanh_sq x]

theorem tanh_gap (x y : ℝ) : tanh x - tanh y = sinh (x-y)/(cosh x*cosh y) := by
  rw [tanh_eq_sinh_div_cosh,tanh_eq_sinh_div_cosh,sinh_sub]
  have a := (cosh_pos x).ne'
  have b := (cosh_pos y).ne'
  field_simp

/-- Exact centering criterion on translates of two arguments. -/
theorem nearer (x y t u : ℝ) (h : |x+y+2*t| ≤ |x+y+2*u|) :
    |tanh (x+u)-tanh (y+u)| ≤ |tanh (x+t)-tanh (y+t)| := by
  have a := Real.cosh_le_cosh.mpr h
  have formula (v : ℝ) :
      2*(cosh (x+v)*cosh (y+v)) = cosh (x+y+2*v)+cosh (x-y) := by
    rw [show x+y+2*v=(x+v)+(y+v) by ring,
        show x-y=(x+v)-(y+v) by ring,cosh_add (x+v) (y+v),cosh_sub (x+v) (y+v)]
    ring
  have pos (v : ℝ) := mul_pos (cosh_pos (x+v)) (cosh_pos (y+v))
  rw [tanh_gap,tanh_gap,add_sub_add_right_eq_sub,add_sub_add_right_eq_sub,abs_div,abs_div,
    abs_of_pos (pos u),abs_of_pos (pos t)]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (pos t) (by linarith [formula u,formula t])

theorem centered (x y : ℝ) :
    |tanh x - tanh y| ≤ 2 * tanh (|x-y|/2) := by
  have a := nearer x y (-(x+y)/2) 0 (by
    rw [show x+y+2*(-(x+y)/2)=0 by ring,abs_zero]
    exact abs_nonneg _)
  rw [add_zero,add_zero,show x+-(x+y)/2=(x-y)/2 by ring,
    show y+-(x+y)/2=-((x-y)/2) by ring,tanh_neg,sub_neg_eq_add,← two_mul,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2),abs_tanh,abs_div,
    abs_of_pos (by norm_num : (0:ℝ)<2)] at a
  exact a

#print axioms contraction
#print axioms tanh_square_lower
#print axioms centered
end Dials
