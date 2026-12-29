import Geometry.Bending
/-! Taylor control on each partial turn. -/
namespace Mirror
noncomputable section
variable {d h p y r b x : ℝ} {n : ℕ}

theorem curvature_step {z : ℝ}
    (a : |x| ≤ 1/20) (c : |y| ≤ |x|)
    (s : 0 ≤ b) (l : 0 ≤ r) (u : r ≤ 1) (k : n*b ≤ 31/1000)
    (v : |y-r^n*x+curve b r n*x^2| ≤ n*(3*b)*|x|^3)
    (m : |z-r*y+b*r*y^2| ≤ 2*b*|y|^3) :
    |z-r^(n+1)*x+curve b r (n+1)*x^2| ≤ (n+1:ℕ)*(3*b)*|x|^3 := by
  have t := square_error a c s l u k v
  have j := m.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) c 3) (by positivity))
  have i := mul_le_mul v u l (by positivity)
  have w := mul_le_mul t (mul_le_mul_of_nonneg_left u s) (mul_nonneg s l) (by positivity)
  rw [← abs_of_nonneg (mul_nonneg s l),← abs_mul] at w
  have v0 : |(y-r^n*x+curve b r n*x^2)*r| ≤ n*(3*b)*|x|^3 := by
    rw [abs_mul,abs_of_nonneg l]
    simpa only [mul_one] using i
  have v1 : |(y^2-(r^n*x)^2)*(b*r)| ≤ |x|^3*b := by simpa using w
  obtain ⟨j1,j2⟩ := abs_le.mp j
  obtain ⟨i1,i2⟩ := abs_le.mp v0
  obtain ⟨w1,w2⟩ := abs_le.mp v1
  rw [Nat.cast_add,Nat.cast_one,curve,pow_succ r n]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem Anchor.power (a : Anchor d h p) (t : |x| ≤ 1/20) (m : (n:ℝ) ≤ d) :
    |(base h p)^[n] (1+x)-1-central h p^n*x+
      curve (bend h p) (central h p) n*x^2| ≤ n*(3*bend h p)*|x|^3 := by
  induction n with
  | zero =>
    simp only [Function.iterate_zero_apply,Nat.cast_zero,pow_zero,curve,zero_mul,one_mul,add_zero]
    rw [add_comm 1,add_sub_cancel_right,sub_self,abs_zero]
  | succ n ih =>
    have i : (n:ℝ) ≤ d := by push_cast at m; linarith
    have k := mul_le_mul_of_nonneg_right i a.bp.le
    have j : basin (1+x) := by simpa [basin] using t
    have c := a.it_in n j
    rw [show 1+x-1=x by ring] at c
    have q := a.cubic (a.it_basin n j)
    rw [Function.iterate_succ_apply']
    exact curvature_step t c a.bp.le a.c1.le a.c2 (by linarith [a.b2]) (ih i) q

theorem Anchor.turn_order (a : Anchor (n:ℝ) h p) (x : ℝ) (t : |x| ≤ 1/20) :
    |(base h p)^[n] (1+x)-1-central h p^n*x+
      curve (bend h p) (central h p) n*x^2| ≤ |x|^3 := by
  have j : n*(3*bend h p) ≤ 1 := by linarith [a.b2]
  apply (a.power t le_rfl).trans
  simpa only [one_mul] using mul_le_mul_of_nonneg_right j (pow_nonneg (abs_nonneg x) 3)

#print axioms Anchor.turn_order
end
end Mirror
