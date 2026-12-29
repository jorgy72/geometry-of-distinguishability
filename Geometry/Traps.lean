import Geometry.Tile
/-! Two separated positive-coordinate contractions. -/
open Real Set
noncomputable section
namespace Duplex

theorem comparisons {a : ℝ} (r : region a) :
    arc a ≤ approxArc a + 150/10^12 ∧ approxArc a ≤ arc a :=
  (arc_bounds r).symm

theorem low_base : 2205/10000 ≤ base (22/100) := by
  have t := (comparisons (a:=2205/10000) (by norm_num [region])).1
  norm_num [approxArc] at t
  have a := Dials.increasing.monotone
    (show arc (2205/10000) ≤ h*(22/100) by unfold h; linarith)
  rw [cancel (by norm_num) (by norm_num)] at a
  exact a

theorem high_base : base (26/100) ≤ 2595/10000 := by
  have t := (comparisons (a:=2595/10000) (by norm_num [region])).2
  norm_num [approxArc] at t
  have a := Dials.increasing.monotone
    (show h*(26/100) ≤ arc (2595/10000) by unfold h; linarith)
  rw [cancel (by norm_num) (by norm_num)] at a
  exact a

theorem low : 22/100 ≤ tanh (h*(2205/10000)-1/1000) := by
  have t := (comparisons (a:=22/100) (by norm_num [region])).1
  norm_num [approxArc] at t
  have a := Dials.increasing.monotone
    (show arc (22/100) ≤ h*(2205/10000)-1/1000 by unfold h; linarith)
  rw [cancel (by norm_num) (by norm_num)] at a
  exact a

theorem high : tanh (h*(2595/10000)+1/1000) ≤ 26/100 := by
  have t := (comparisons (a:=26/100) (by norm_num [region])).2
  norm_num [approxArc] at t
  have a := Dials.increasing.monotone
    (show h*(2595/10000)+1/1000 ≤ arc (26/100) by unfold h; linarith)
  rw [cancel (by norm_num) (by norm_num)] at a
  exact a

theorem initial : region (tanh (1/4)) ∧ region (1/4/h) := by
  have a := (comparisons (a:=22/100) (by norm_num [region])).1
  have b := (comparisons (a:=26/100) (by norm_num [region])).2
  norm_num [approxArc] at a b
  have u := Dials.increasing.monotone (show arc (22/100) ≤ 1/4 by linarith)
  have v := Dials.increasing.monotone (show 1/4 ≤ arc (26/100) by linarith)
  rw [cancel (by norm_num) (by norm_num)] at u v
  exact ⟨⟨u,v⟩,by norm_num [region,h]⟩

theorem rect_base {x : ℝ} (hx : region x) :
    2205/10000 ≤ base x ∧ base x ≤ 2595/10000 := by
  have a : Monotone base :=
    fun _ _ e => Dials.increasing.monotone (mul_le_mul_of_nonneg_left e hp.le)
  exact ⟨low_base.trans (a hx.1),(a hx.2).trans high_base⟩

theorem in_base {x : ℝ} (hx : region x) : region (base x) :=
  ⟨by linarith [(rect_base hx).1],by linarith [(rect_base hx).2]⟩

theorem in_branch (c : Bool) {x : ℝ} (hx : region x) : region (branch c x) := by
  have a := mul_le_mul_of_nonneg_left (rect_base hx).1 hp.le
  have b := mul_le_mul_of_nonneg_left (rect_base hx).2 hp.le
  exact ⟨low.trans (Dials.increasing.monotone (by cases c <;> norm_num [σ] <;> linarith)),
    (Dials.increasing.monotone (by cases c <;> norm_num [σ] <;> linarith)).trans high⟩

theorem derivative (x : ℝ) : HasDerivAt tanh (1-tanh x^2) x := by
  have a : cosh x ^ 2 = 1+sinh x ^ 2 := by linarith [cosh_sq_sub_sinh_sq x]
  have t : 1 / cosh x^2 = 1-tanh x^2 :=
    (div_eq_iff (pow_pos (cosh_pos _) _).ne').mpr (by
      rw [a]; linarith [Dials.tanh_sq x])
  rw [← t]
  exact Dials.deriv_at x

theorem slope_ctl {x y : ℝ} (a : 22/100 ≤ tanh x) (b : 22/100 ≤ tanh y) :
    |tanh x-tanh y| ≤ 9516/10000*|x-y| := by
  have key {s t : ℝ} (h : s < t) (l : 22/100 ≤ tanh s) :
      tanh t-tanh s ≤ 9516/10000*(t-s) := by
    obtain ⟨v,w,q⟩ := exists_hasDerivAt_eq_slope tanh (fun z => 1-tanh z^2)
      h Dials.cont.continuousOn (fun _ _ => derivative _)
    have g : 1 - tanh v^2 ≤ 9516/10000 := by
      have d := l.trans (Dials.increasing.monotone w.1.le)
      nlinarith
    rw [q] at g
    exact (div_le_iff₀ (sub_pos.mpr h)).mp g
  rcases lt_trichotomy x y with t|t|t
  · rw [abs_of_neg (sub_neg.mpr (Dials.increasing t)),abs_of_neg (sub_neg.mpr t)]
    linarith [key t a]
  · subst y; simp
  · rw [abs_of_pos (sub_pos.mpr (Dials.increasing t)),abs_of_pos (sub_pos.mpr t)]
    exact key t b

theorem base_ctl {x y : ℝ} (a : region x) (b : region y) :
    |base x-base y| ≤ 971/1000*|x-y| := by
  have t := slope_ctl (in_base a).1 (in_base b).1
  rw [← mul_sub,abs_mul,abs_of_pos hp] at t
  unfold base h at *
  linarith [abs_nonneg (x-y)]

theorem branch_ctl (c : Bool) {x y : ℝ} (a : region x) (b : region y) :
    |branch c x - branch c y| ≤ 19/20*|x-y| := by
  have t := slope_ctl (in_branch c a).1 (in_branch c b).1
  rw [add_sub_add_right_eq_sub,← mul_sub,abs_mul,abs_of_pos hp] at t
  have r := base_ctl a b
  change |_ - _| ≤ _ at t
  unfold branch h
  unfold h at t
  linarith only [t,r,abs_nonneg (x-y)]

#print axioms branch_ctl
end Duplex
