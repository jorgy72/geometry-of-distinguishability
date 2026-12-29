import Geometry.Sigmoid
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.LinearCombination
/-!
  Analytic inverse and a rational enclosure on a short positive interval.
  The separate numerical certificate never evaluates logarithms.
-/
open Real Set
noncomputable section
namespace Duplex

def arc (x : ℝ) := log ((1+x)/(1-x))/2

def region (x : ℝ) : Prop := 22/100 ≤ x ∧ x ≤ 26/100

def h : ℝ := 51/50

def invStep (s x : ℝ) := (arc x - s)/h

def slope (x : ℝ) := 1/(h*(1-x^2))

theorem hp : 0 < h := by norm_num [h]

theorem exp_form (x : ℝ) : tanh x = (exp (2*x)-1) / (exp (2*x)+1) := by
  rw [tanh_eq_sinh_div_cosh,sinh_eq,cosh_eq,exp_neg,two_mul,exp_add]
  have p := exp_pos x
  have n : exp x + (exp x)⁻¹ ≠ 0 := by positivity
  have m : exp x * exp x + 1 ≠ 0 := by positivity
  field_simp

theorem cancel {x : ℝ} (l : -1 < x) (u : x < 1) : tanh (arc x) = x := by
  have p : 0 < 1-x := by linarith
  have q : 0 < 1+x := by linarith
  have r := div_pos q p
  rw [exp_form,arc,mul_div_cancel₀ _ two_ne_zero,exp_log r]
  apply (div_eq_iff (by positivity : (1+x)/(1-x)+1 ≠ 0)).mpr
  field_simp
  ring

theorem at_der {x : ℝ} (l : -1 < x) (u : x < 1) :
    HasDerivAt arc (1/(1-x^2)) x := by
  have p : 0 < 1-x := by linarith
  have q : 0 < 1+x := by linarith
  have r : 0 < 1-x^2 := by nlinarith
  have g := ((hasDerivAt_const x (1:ℝ)).add (hasDerivAt_id' x)).div
      ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id' x)) p.ne'
  have t := (g.log (div_pos q p).ne').div_const 2
  convert t using 1
  field_simp
  ring

theorem step_der {x : ℝ} (hx : region x) (s : ℝ) :
    HasDerivAt (invStep s) (slope x) x := by
  have t := ((at_der (x:=x) (by linarith [hx.1]) (by linarith [hx.2])).sub_const s).div_const h
  unfold slope
  rw [mul_comm,← div_div]
  exact t

theorem slope_bounds {x : ℝ} (hx : region x) :
    0 < slope x ∧ slope x ≤ 1055/1000 := by
  have xp : 0 < 1-x^2 := by nlinarith [hx.1,hx.2]
  unfold slope h
  refine ⟨by positivity,(div_le_iff₀ (by positivity)).mpr ?_⟩
  nlinarith [hx.1,hx.2]

theorem slope_change {x y : ℝ} (hx : region x) (hy : region y) :
    |slope x-slope y| ≤ 3/5 * |x-y| := by
  have xp : 0 < 1-x^2 := by nlinarith [hx.1,hx.2]
  have yp : 0 < 1-y^2 := by nlinarith [hy.1,hy.2]
  have a : slope x-slope y = slope x*slope y*h*(x+y)*(x-y) := by
    have : 0 < h := hp
    unfold slope
    field_simp
    ring
  have b := mul_le_mul (slope_bounds hx).2 (slope_bounds hy).2
    (slope_bounds hy).1.le (by norm_num)
  have c := mul_le_mul b (show x+y ≤ 52/100 by linarith [hx.2,hy.2])
    (by linarith [hx.1,hy.1]) (by norm_num)
  rw [a,abs_mul,abs_of_pos (show 0 < slope x*slope y*h*(x+y) by
    have := hp
    have := (slope_bounds hx).1
    have := (slope_bounds hy).1
    have : 0 < x+y := by linarith [hx.1,hy.1]
    positivity)]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  unfold h
  linarith

theorem secant {x y : ℝ} (hx : region x) (hy : region y) (s : ℝ) :
    ∃ c, region c ∧ |c-y| ≤ |x-y| ∧
      invStep s x - invStep s y = slope c * (x-y) := by
  have key (u v : ℝ) (lo : region u) (hi : region v) (a : u < v) :
      ∃ c ∈ Ioo u v, invStep s v - invStep s u = slope c * (v-u) := by
    have e {t : ℝ} (h₁ : u ≤ t) (h₂ : t ≤ v) := step_der
      (x:=t) (show region t from ⟨lo.1.trans h₁,h₂.trans hi.2⟩) s
    obtain ⟨c,w,q⟩ := exists_hasDerivAt_eq_slope (invStep s) slope a
      (fun _ h => (e h.1 h.2).continuousAt.continuousWithinAt)
      (fun _ h => e h.1.le h.2.le)
    exact ⟨c,w,((eq_div_iff (sub_pos.mpr a).ne').mp q).symm⟩
  rcases lt_trichotomy x y with l|l|l
  · obtain ⟨c,r,t⟩ := key x y hx hy l
    rw [abs_of_neg (sub_neg.mpr l)]
    exact ⟨c,⟨hx.1.trans r.1.le,r.2.le.trans hy.2⟩,
      abs_le.mpr ⟨by linarith [r.1,r.2],by linarith [r.2]⟩,by linarith⟩
  · subst x; exact ⟨y,hy,le_rfl,by simp⟩
  · obtain ⟨c,r,t⟩ := key y x hy hx l
    rw [abs_of_pos (sub_pos.mpr l)]
    exact ⟨c,⟨hy.1.trans r.1.le,r.2.le.trans hx.2⟩,
      abs_le.mpr ⟨by linarith [r.1],by linarith [r.2]⟩,t⟩

def approxArc (x : ℝ) := x+x^3/3+x^5/5+x^7/7+x^9/9+x^11/11+x^13/13+x^15/15

theorem remainder_der {x : ℝ} (l : -1 < x) (u : x < 1) :
    HasDerivAt (fun z => arc z - approxArc z) (x^16/(1-x^2)) x := by
  have a := hasDerivAt_id' x
  have b := a.add ((a.pow 3).div_const 3)
  have c := b.add ((a.pow 5).div_const 5)
  have d := c.add ((a.pow 7).div_const 7)
  have e := d.add ((a.pow 9).div_const 9)
  have f := e.add ((a.pow 11).div_const 11)
  have g := f.add ((a.pow 13).div_const 13)
  have w := g.add ((a.pow 15).div_const 15)
  convert (at_der l u).sub w using 1
  norm_num
  have p : 0 < 1-x^2 := by nlinarith
  field_simp
  ring

theorem arc_bounds {x : ℝ} (r : region x) :
    approxArc x ≤ arc x ∧ arc x ≤ approxArc x + 150/10^12 := by
  have xp : 0 < x := by linarith [r.1]
  obtain ⟨c,t,b⟩ := exists_hasDerivAt_eq_slope (fun z => arc z - approxArc z)
    (fun z => z^16/(1-z^2)) xp
    (fun _ h => (remainder_der (by linarith [h.1]) (by linarith [h.2,r.2])).continuousAt.continuousWithinAt)
    (fun _ h => remainder_der (by linarith [h.1]) (by linarith [h.2,r.2]))
  have e : arc 0 - approxArc 0 = 0 := by norm_num [arc,approxArc]
  rw [e,sub_zero,sub_zero] at b
  have eq := (eq_div_iff xp.ne').mp b
  have m : c ≤ 26/100 := t.2.le.trans r.2
  have k : 1-(26/100:ℝ)^2 ≤ 1-c^2 := by nlinarith [t.1]
  have j := div_le_div₀ (by norm_num : (0:ℝ) ≤ (26/100:ℝ)^16) (pow_le_pow_left₀ t.1.le m 16)
      (by norm_num : (0:ℝ)<1-(26/100:ℝ)^2) k
  have n := mul_le_mul j r.2 xp.le (by norm_num)
  have d : 0 < 1-c^2 := by linarith
  have w : 0 ≤ c^16/(1-c^2)*x := by positivity
  constructor <;> linarith

#print axioms arc_bounds
end Duplex
