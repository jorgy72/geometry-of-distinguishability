import Geometry.Rises
/-! Elementary remainder estimate. Two uses of the first derivative,
without a third-derivative formalization. -/
namespace Mirror
noncomputable section
open Real Set
variable {d h p x : ℝ}

theorem segment {g j : ℝ → ℝ} (a : ∀ t, HasDerivAt g (j t) t) (x : ℝ) :
    ∃ z, |z-1| ≤ |x-1| ∧ g x-g 1 = j z*(x-1) := by
  have b {l u : ℝ} (c : l < u) :
      ∃ z ∈ Ioo l u, g u-g l = j z*(u-l) := by
    obtain ⟨z,m,t⟩ := exists_hasDerivAt_eq_slope g j c
      (fun t _ => (a t).continuousAt.continuousWithinAt) (fun t _ => a t)
    exact ⟨z,m,((eq_div_iff (sub_pos.mpr c).ne').mp t).symm⟩
  rcases lt_trichotomy x 1 with k|k|k
  · obtain ⟨z,m,e⟩ := b k
    rw [abs_of_neg (sub_neg.mpr k)]
    exact ⟨z,abs_le.mpr ⟨by linarith [m.1],by linarith [m.2]⟩,by linarith⟩
  · subst x; exact ⟨1,le_rfl,by simp⟩
  obtain ⟨z,m,e⟩ := b k
  rw [abs_of_pos (sub_pos.mpr k)]
  exact ⟨z,abs_le.mpr ⟨by linarith [m.1],by linarith [m.2]⟩,e⟩

theorem Anchor.var (a : Anchor d h p) (t : basin x) :
    |slope h p x-central h p| ≤ 3*bend h p*|x-1| := by
  have i := a.coarse t
  have g : |base h p x+1| ≤ 3 :=
    abs_le.mpr ⟨by linarith [i.1],by linarith [i.2]⟩
  have v : slope h p x-central h p =
      -(bend h p*((base h p x+1)*(base h p x-1))) := by unfold slope central; ring
  rw [v,abs_neg,abs_mul,abs_mul,abs_of_pos a.bp,show
    3*bend h p*|x-1|=bend h p*(3*|x-1|) by ring]
  exact mul_le_mul_of_nonneg_left (mul_le_mul g (a.inward t) (abs_nonneg _) (by norm_num)) a.bp.le

theorem Anchor.quad (a : Anchor d h p) (t : basin x) :
    |base h p x-1-central h p*(x-1)| ≤ 3*bend h p*|x-1|^2 := by
  have m (y : ℝ) : HasDerivAt (fun w => base h p w - central h p*(w-1))
      (slope h p y-central h p) y := by
    simpa only [mul_one] using
      (a.at_point y).sub (((hasDerivAt_id' y).sub_const 1).const_mul (central h p))
  obtain ⟨z,b,f⟩ := segment m x
  simp only [a.fixed,sub_self,mul_zero,sub_zero] at f
  have j := a.var (x:=z) (b.trans t)
  have g := a.bp
  rw [sub_right_comm,f,abs_mul,sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (j.trans (mul_le_mul_of_nonneg_left b (by positivity))) (abs_nonneg _)

theorem Anchor.var2 (a : Anchor d h p) (t : basin x) :
    |slope h p x-central h p+2*bend h p*central h p*(x-1)| ≤ 2*bend h p*|x-1|^2 := by
  have j := a.quad t
  have i := a.inward t
  have f : slope h p x-central h p+2*bend h p*central h p*(x-1) =
      -(bend h p*((base h p x-1)^2+2*(base h p x-1-central h p*(x-1)))) := by
    unfold slope central
    ring
  rw [f,abs_neg,abs_mul,abs_of_pos a.bp,show 2*bend h p*|x-1|^2=bend h p*(2*|x-1|^2) by ring]
  apply mul_le_mul_of_nonneg_left _ a.bp.le
  have k := pow_le_pow_left₀ (abs_nonneg _) i 2
  rw [sq_abs (base h p x-1)] at k
  have u := mul_le_mul_of_nonneg_right a.bp2 (sq_nonneg |x-1|)
  obtain ⟨l,hx⟩ := abs_le.mp j
  exact abs_le.mpr ⟨by linarith [sq_nonneg (base h p x-1),sq_nonneg |x-1|],
    by linarith [sq_nonneg |x-1|]⟩

theorem Anchor.cubic (a : Anchor d h p) (t : basin x) :
    |base h p x-1-central h p*(x-1)+bend h p*central h p*(x-1)^2| ≤
      2*bend h p*|x-1|^3 := by
  have m (y : ℝ) : HasDerivAt (fun w => base h p w - central h p*(w-1)
        + bend h p*central h p*(w-1)^2)
      (slope h p y-central h p+2*bend h p*central h p*(y-1)) y := by
    have k := (hasDerivAt_id' y).sub_const 1
    convert ((a.at_point y).sub (k.const_mul (central h p))).add
      ((k.pow 2).const_mul (bend h p*central h p)) using 1
    ring
  obtain ⟨z,b,f⟩ := segment m x
  simp only [a.fixed,sub_self,zero_pow (by decide : 2≠0),mul_zero,sub_zero,add_zero] at f
  have j := a.var2 (x:=z) (b.trans t)
  have g := a.bp
  rw [show base h p x-1-central h p*(x-1)+bend h p*central h p*(x-1)^2 =
    base h p x-central h p*(x-1)+bend h p*central h p*(x-1)^2-1 by ring,
    f,abs_mul,pow_succ,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (j.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) b 2) (by positivity))) (abs_nonneg _)

#print axioms Anchor.cubic
end
end Mirror
