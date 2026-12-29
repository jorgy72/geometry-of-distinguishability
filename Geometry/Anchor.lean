import Geometry.Inverse
/-! Positive fixed points of the small-gain sigmoid. -/
open Set Real
namespace Mirror
noncomputable section
variable {d h p x : ℝ}

structure Anchor (d h p : ℝ) : Prop where
  size : 2 ≤ d
  gain : d*(h-1) = 1/100
  pos : 0 < p
  small : p < 1
  lo : 295/10000 ≤ d*p^2
  hi : d*p^2 ≤ 3/100
  eq : tanh (h*p) = p

theorem cut (a : 0 < x) (b : x < 1) (t : ℝ) :
    ∃ c ∈ Ioo 0 x, Duplex.arc x - (x+t*(x^3/3)) = (c^2/(1-c^2)-t*c^2)*x := by
  let f (z : ℝ) := Duplex.arc z - (z+t*(z^3/3))
  have g {z : ℝ} (l : 0 ≤ z) (u : z ≤ x) :
      HasDerivAt f (z^2/(1-z^2)-t*z^2) z := by
    have m : 0 < 1-z^2 := by nlinarith
    have y := hasDerivAt_id' z
    convert (Duplex.at_der (show -1 < z by linarith) (by linarith)).sub
      (y.add ((((y.pow 3).div_const 3)).const_mul t)) using 1
    norm_num
    field_simp
    ring
  obtain ⟨c,i,q⟩ := exists_hasDerivAt_eq_slope f (fun z => z^2/(1-z^2)-t*z^2) a
    (fun _ h => (g h.1 h.2).continuousAt.continuousWithinAt)
    (fun _ h => g h.1.le h.2.le)
  rw [show f 0 = 0 by norm_num [f,Duplex.arc],sub_zero,sub_zero] at q
  exact ⟨c,i,((eq_div_iff a.ne').mp q).symm⟩

theorem arc_band (a : 0 < x) (b : x < 1) :
    x+x^3/3 ≤ Duplex.arc x ∧ Duplex.arc x ≤ x+1/(1-x^2)*(x^3/3) := by
  obtain ⟨c,i,q⟩ := cut a b 1
  obtain ⟨z,j,w⟩ := cut a b (1/(1-x^2))
  have l : 0 < 1-c^2 := by nlinarith [i.1,i.2]
  have u : 0 < 1-x^2 := by nlinarith
  have y : c^2 ≤ c^2/(1-c^2) := by
    apply (le_div_iff₀ l).mpr
    nlinarith [sq_nonneg (c^2)]
  have k : z^2/(1-z^2) ≤ 1/(1-x^2)*z^2 := by
    rw [div_mul_eq_mul_div,one_mul]
    exact div_le_div_of_nonneg_left (sq_nonneg _) u (by nlinarith [j.1,j.2])
  constructor
  · linarith [mul_nonneg (sub_nonneg.mpr y) a.le]
  · linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr k) a.le]

theorem anchor_exists (s : 2 ≤ d) (g : d*(h-1)=1/100) : ∃ p, Anchor d h p := by
  have a : 0 < d := by linarith
  let u := √(295/10000/d)
  let v := √(3/100/d)
  have l : 0 < u := by unfold u; positivity
  have t : u ≤ v := sqrt_le_sqrt (div_le_div_of_nonneg_right (by norm_num) a.le)
  have u0 : d*u^2 = 295/10000 := by
    unfold u
    rw [sq_sqrt (by positivity),mul_div_cancel₀ _ a.ne']
  have v0 : d*v^2 = 3/100 := by
    unfold v
    rw [sq_sqrt (by positivity),mul_div_cancel₀ _ a.ne']
  have z : u^2 ≤ 15/1000 := by nlinarith [mul_nonneg (sub_nonneg.mpr s) (sq_nonneg u)]
  have r : v < 1 := by
    have : v^2 ≤ 15/1000 := by nlinarith [mul_nonneg (sub_nonneg.mpr s) (sq_nonneg v)]
    nlinarith
  have w : 1/(1-u^2)*(u^3/3) ≤ (h-1)*u := by
    have f : 0 < 1-u^2 := by linarith
    rw [div_mul_eq_mul_div,one_mul]
    apply (div_le_iff₀ f).mpr
    apply le_of_mul_le_mul_left _ a
    linarith [mul_le_mul_of_nonneg_right z l.le,
      congrArg (fun x => x*u) u0, congrArg (fun x => x*u*(1-u^2)) g]
  have i : Duplex.arc u - h*u ≤ 0 := by
    linarith [(arc_band l (lt_of_le_of_lt t r)).2]
  have j : 0 ≤ Duplex.arc v - h*v := by
    have q : (h-1)*v = v^3/3 := by
      apply mul_left_cancel₀ a.ne'
      linarith [congrArg (fun x => x*v) v0,congrArg (fun x => x*v) g]
    linarith [(arc_band (l.trans_le t) r).1]
  have c : ContinuousOn (fun x => Duplex.arc x - h*x) (Icc u v) := by
    intro x k
    exact ((Duplex.at_der (by linarith [k.1] : -1<x) (by linarith [k.2])).sub
      ((hasDerivAt_id' x).const_mul h)).continuousAt.continuousWithinAt
  obtain ⟨p,y,e⟩ := intermediate_value_Icc t c (show (0:ℝ) ∈ Icc _ _ from ⟨i,j⟩)
  have b := l.trans_le y.1
  have m := y.2.trans_lt r
  refine ⟨p,s,g,b,m,?_,?_,?_⟩
  · rw [← u0]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ l.le y.1 2) a.le
  · rw [← v0]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ b.le y.2 2) a.le
  · rw [← sub_eq_zero.mp e]
    exact Duplex.cancel (by linarith) m

#print axioms anchor_exists
end
end Mirror
