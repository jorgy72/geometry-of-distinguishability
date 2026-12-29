import Geometry.ScalePair
/-! Sufficient smoothness and expansion estimates on a scalar map. -/
namespace Mirror
noncomputable section

def basin (x : ℝ) := |x-1| ≤ 1/20

structure Bend (f : ℝ → ℝ) (r A : ℝ) : Prop where
  rate : Rate r
  alo : 28/1000 ≤ A
  ahi : A ≤ 31/1000
  cont : Continuous f
  fix : f 1 = 1
  rise : ∀ {x y}, basin x → basin y → x ≤ y →
    975/1000*(y-x) ≤ f y - f x ∧ f y - f x ≤ 985/1000*(y-x)
  order : ∀ x : ℝ, |x| ≤ 1/20 →
    |f (1+x)-1-r*x+A*x^2| ≤ |x|^3

structure Drive (e : ℝ) : Prop where
  pos : 0 < e
  hi : e ≤ 6/10000000

variable {f : ℝ → ℝ} {r A e s u v x y : ℝ}

theorem center : basin 1 := by norm_num [basin]

theorem Bend.small (b : Bend f r A) (h : Drive e) : Small (A*e) := by
  exact ⟨mul_pos (by linarith [b.alo]) h.pos,by
    linarith [mul_le_mul_of_nonneg_right b.ahi h.pos.le,h.hi]⟩

theorem Drive.near (h : Drive e) {a : ℝ} (ha : |a| ≤ 5) : basin (1+e*a) := by
  rw [basin,add_comm 1,add_sub_cancel_right,abs_mul,abs_of_pos h.pos]
  linarith [mul_le_mul_of_nonneg_left ha h.pos.le,h.hi]

theorem Bend.pre (b : Bend f r A) (h : Drive e)
    (hu : |u| ≤ 3) (hv : |v| ≤ 50) (hs : |s| ≤ 1) :
    ∃ a : ℝ, |a| ≤ 5 ∧ f (1+e*a)+s*e = 1+e*u-A*e^2*v := by
  have l := abs_le.mp hu
  have j := abs_le.mp hs
  have z : |A*e*v| ≤ 1/100 := by
    have H := b.small h
    rw [abs_mul, abs_of_pos H.pos]
    linarith [mul_le_mul_of_nonneg_left hv H.pos.le,H.hi]
  have a := abs_le.mp z
  have c : Continuous (fun a => f (1+e*a)+s*e) := by
    exact (b.cont.comp (continuous_const.add (continuous_const.mul continuous_id'))).add
      continuous_const
  have g := b.rise (h.near (a:=-5) (by norm_num)) center (by linarith [h.pos])
  have p := b.rise center (h.near (a:=5) (by norm_num)) (by linarith [h.pos])
  have u0 := mul_le_mul_of_nonneg_left (show -48/10 ≤ u-s-A*e*v by
    linarith [l.1,j.2,a.2]) h.pos.le
  have u1 := mul_le_mul_of_nonneg_left (show u-s-A*e*v ≤ 48/10 by
    linarith [l.2,j.1,a.1]) h.pos.le
  have L : f (1+e*(-5))+s*e ≤ 1+e*u-A*e^2*v := by
    linarith [g.1,b.fix,h.pos]
  have U : 1+e*u-A*e^2*v ≤ f (1+e*5)+s*e := by
    linarith [p.1,b.fix,h.pos]
  obtain ⟨t,ht,eq⟩ := intermediate_value_Icc (show (-5:ℝ) ≤ 5 by norm_num)
    c.continuousOn (show 1+e*u-A*e^2*v ∈ Set.Icc _ _ from ⟨L,U⟩)
  exact ⟨t,abs_le.mpr ht,eq⟩

theorem Bend.error (b : Bend f r A) (h : Drive e)
    (hx : |x| ≤ 5) (eq : f (1+e*x)+s*e=1+e*u-A*e^2*v) :
    |r*x-(A*e)*x^2+s-u+(A*e)*v| ≤ 3/1000*(A*e) := by
  have o := b.order (e*x) (by simpa [basin] using h.near hx)
  have g : |e*x| ≤ e*5 := by
    rw [abs_mul,abs_of_pos h.pos]
    exact mul_le_mul_of_nonneg_left hx h.pos.le
  have p : 125*e ≤ 3/1000*A := by linarith [h.hi,b.alo]
  apply le_of_mul_le_mul_left _ h.pos
  rw [← abs_of_pos h.pos,← abs_mul,abs_of_pos h.pos]
  rw [show e*(r*x-A*e*x^2+s-u+A*e*v)=-(f (1+e*x)-1-r*(e*x)+A*(e*x)^2) by
    linarith,abs_neg]
  apply (o.trans (pow_le_pow_left₀ (abs_nonneg _) g 3)).trans
  linarith [mul_le_mul_of_nonneg_right p (sq_nonneg e)]

end
end Mirror
