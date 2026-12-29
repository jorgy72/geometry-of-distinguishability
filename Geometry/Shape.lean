import Geometry.Anchor
import Geometry.Window
/-! A uniform local contraction estimate for each individual rotation step. -/
open Real Set
namespace Mirror
noncomputable section
variable {d h p x y : ℝ}

def base (h p x : ℝ) := tanh (h*p*x)/p
def bend (h p : ℝ) := h*p^2
def central (h p : ℝ) := h-bend h p
def slope (h p x : ℝ) := h-bend h p * base h p x ^ 2
def floorRate (d : ℝ) := 1-25/1000/d
def roofRate (d : ℝ) := 1-16/1000/d

theorem Anchor.dp (a : Anchor d h p) : 0 < d := by linarith [a.size]
theorem Anchor.one (a : Anchor d h p) : 1 ≤ h := by
  apply le_of_mul_le_mul_left _ a.dp
  linarith [a.gain]
theorem Anchor.ceiling (a : Anchor d h p) : h ≤ 1005/1000 := by
  apply le_of_mul_le_mul_left _ a.dp
  linarith [a.gain,a.size]
theorem Anchor.hp (a : Anchor d h p) : 0 < h := by linarith [a.one]
theorem Anchor.bp (a : Anchor d h p) : 0 < bend h p := mul_pos a.hp (pow_pos a.pos _)
theorem Anchor.b1 (a : Anchor d h p) : 295/10000 ≤ d*bend h p := by
  unfold bend
  linarith [mul_le_mul a.lo a.one (by norm_num) (mul_nonneg a.dp.le (sq_nonneg p))]
theorem Anchor.b2 (a : Anchor d h p) : d*bend h p ≤ 3015/100000 := by
  unfold bend
  linarith [mul_le_mul a.hi a.ceiling a.hp.le (by norm_num)]
theorem Anchor.bp2 (a : Anchor d h p) : bend h p ≤ 16/1000 := by
  linarith [mul_le_mul_of_nonneg_right a.size a.bp.le,a.b2]
theorem Anchor.c1 (a : Anchor d h p) : 0 < central h p := by
  unfold central
  linarith [a.one,a.bp2]
theorem Anchor.c2 (a : Anchor d h p) : central h p ≤ 1 := by
  apply le_of_mul_le_mul_left _ a.dp
  unfold central
  linarith [a.b1,a.gain]

theorem Anchor.fixed (a : Anchor d h p) : base h p 1 = 1 := by
  rw [base,mul_one,a.eq,div_self a.pos.ne']

theorem Anchor.at_point (a : Anchor d h p) (x : ℝ) :
    HasDerivAt (base h p) (slope h p x) x := by
  have z := (Dials.deriv_at (h*p*x)).comp x ((hasDerivAt_id' x).const_mul (h*p))
  have s : 1/cosh (h*p*x)^2 = 1-tanh (h*p*x)^2 := by
    rw [tanh_eq_sinh_div_cosh,div_pow]
    have m := cosh_pos (h*p*x)
    field_simp
  convert z.div_const p using 1
  unfold slope bend base
  rw [s]
  have := a.pos
  field_simp
  ring

theorem Anchor.cont (_a : Anchor d h p) : Continuous (base h p) :=
  (Dials.cont.comp (continuous_const.mul continuous_id')).div_const _

theorem Anchor.coarse (a : Anchor d h p) (t : basin x) :
    94/100 ≤ base h p x ∧ base h p x ≤ 106/100 := by
  have z := Dials.contraction (h*p*x) (h*p)
  rw [a.eq,← mul_sub_one,abs_mul,abs_of_pos (mul_pos a.hp a.pos)] at z
  have f := mul_le_mul a.ceiling t (abs_nonneg _) (by norm_num)
  have k := mul_le_mul_of_nonneg_left f a.pos.le
  have w := abs_le.mp z
  unfold base
  exact ⟨(le_div_iff₀ a.pos).mpr (by linarith [a.pos]),
    (div_le_iff₀ a.pos).mpr (by linarith [a.pos])⟩

theorem Anchor.rates (a : Anchor d h p) :
    0 < floorRate d ∧ floorRate d ≤ roofRate d ∧ roofRate d ≤ 1 := by
  have l := a.dp
  have t := div_le_div_of_nonneg_right (by norm_num : (16:ℝ)/1000 ≤ 25/1000) l.le
  unfold roofRate floorRate
  exact ⟨sub_pos.mpr ((div_lt_iff₀ l).mpr (by linarith [a.size])),
    by linarith,sub_le_self _ (by positivity)⟩

theorem Anchor.slopes (a : Anchor d h p) (t : basin x) :
    floorRate d ≤ slope h p x ∧ slope h p x ≤ roofRate d := by
  obtain ⟨m,n⟩ := a.coarse t
  have l := mul_le_mul a.b1 (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤94/100) m 2)
    (by norm_num) (mul_nonneg a.dp.le a.bp.le)
  have u := mul_le_mul a.b2 (pow_le_pow_left₀ (by linarith) n 2) (sq_nonneg _) (by norm_num)
  unfold slope floorRate roofRate
  constructor <;> apply le_of_mul_le_mul_left _ a.dp <;>
    linarith [a.gain,mul_div_cancel₀ ((25:ℝ)/1000) a.dp.ne',
      mul_div_cancel₀ ((16:ℝ)/1000) a.dp.ne']

#print axioms Anchor.slopes
end
end Mirror
