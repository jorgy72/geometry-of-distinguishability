import Geometry.Coedit
import Geometry.Inverse
/-! Quantitative secants for the three-state construction. -/
open Real
noncomputable section
namespace Coedit

def T : ℝ := 24542627 / 100000000
def g : ℝ := tanh T

theorem Tpos : 0 < T := by norm_num [T]
theorem gbounds : 2406144/10000000 ≤ g ∧ g ≤ 2406146/10000000 := by
  have lem (x : ℝ) (w : Duplex.region x) : tanh (Duplex.arc x) = x :=
    Duplex.cancel (by linarith [w.1]) (by linarith [w.2])
  have u : Duplex.region (2406144/10000000) := by norm_num [Duplex.region]
  have v : Duplex.region (2406146/10000000) := by norm_num [Duplex.region]
  have a := (Duplex.arc_bounds u).2
  have b := (Duplex.arc_bounds v).1
  norm_num [Duplex.approxArc] at a b
  unfold g T
  constructor
  · rw [← lem _ u]
    exact Dials.increasing.monotone (by linarith)
  · rw [← lem _ v]
    exact Dials.increasing.monotone (by linarith)

theorem gpos : 0 < g := by linarith [gbounds.1]

theorem short {x : ℝ} (h : |x| ≤ 3) : cosh x ≤ 27 := by
  apply (Real.cosh_le_cosh.mpr (show |x| ≤ |(3:ℝ)| by simpa using h)).trans
  have e1 : exp 1 ≤ 3 := by
    have r := Real.add_one_le_exp (-(1/10))
    rw [Real.exp_neg] at r
    have k : exp (1/10) ≤ 10/9 := by
      have h2 := (le_inv_comm₀ (by norm_num : 0 < -(1/10:ℝ)+1) (exp_pos _)).mp r
      norm_num at h2
      linarith
    have v := pow_le_pow_left₀ (exp_pos _).le k 10
    rw [← Real.exp_nat_mul,show (10:ℕ)*(1/10:ℝ)=1 by norm_num] at v
    norm_num at v
    exact v.trans (by norm_num)
  have u := pow_le_pow_left₀ (exp_pos _).le e1 3
  rw [show (3:ℝ)=(3:ℕ)*(1:ℝ) by norm_num,Real.cosh_eq,Real.exp_nat_mul]
  have v : exp (-((3:ℕ)*(1:ℝ))) ≤ exp 0 := exp_le_exp.mpr (by norm_num)
  rw [exp_zero] at v
  norm_num at u
  exact (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    ((add_le_add u v).trans (by norm_num))

theorem secant {x y : ℝ} (a : |x| ≤ 3) (b : |y| ≤ 3) (r : y ≤ x) :
    x-y ≤ 1000*(tanh x - tanh y) := by
  rw [Dials.tanh_gap]
  have p := mul_pos (cosh_pos x) (cosh_pos y)
  have q := mul_le_mul (short a) (short b) (cosh_pos y).le (by norm_num)
  have c := Dials.sinh_lower (sub_nonneg.mpr r)
  rw [← mul_div_assoc,le_div_iff₀ p]
  linarith only [mul_le_mul_of_nonneg_left q (sub_nonneg.mpr r),r,c]

theorem robust {x y e : ℝ} (a : |x| ≤ 3) (b : |y| ≤ 3) (p : 0 ≤ e)
    (r : tanh x - tanh y ≤ e) : x-y ≤ 1000*e := by
  rcases le_total y x with j|j
  · linarith only [secant a b j,r]
  · linarith only [j,p]

theorem tanh_two : tanh (2*T) < 47/100 := by
  have u : tanh (2*T)*(1+g^2)=2*g := by
    unfold g
    rw [two_mul,tanh_eq_sinh_div_cosh,tanh_eq_sinh_div_cosh,sinh_add,cosh_add]
    have a : cosh T ≠ 0 := (cosh_pos _).ne'
    have b : cosh T*cosh T+sinh T*sinh T ≠ 0 := by
      rw [← sq,← sq]
      positivity
    field_simp
    ring
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ 1+g^2 by positivity)
  rw [u]
  nlinarith [gbounds.1,gbounds.2]

end Coedit
