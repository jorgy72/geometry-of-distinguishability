import Geometry.Window
/-! A paired region in normalized preactivation coordinates. -/
namespace Mirror
noncomputable section
variable {f : ℝ → ℝ} {r A e u v x y : ℝ}

theorem magnitude {t a b : ℝ} (_ht : 0 < t)
    (hx : 2*x = a-b) (hy : 2*t*y= -(a+b)) :
    x-t*y=a ∧ -x-t*y=b :=
  ⟨by linarith,by linarith⟩

theorem Bend.criterion (b : Bend f r A) (h : Drive e) :
    Local f r A e := by
  refine ⟨b.rate,?_⟩
  intro s u v P
  have g : |sig s| ≤ 1 := by cases s <;> norm_num [sig]
  obtain ⟨a,ha,ra⟩ := b.pre h P.1 P.2 g
  obtain ⟨d,hd,rd⟩ := b.pre h (u:=-u) (s:=-sig s)
    (by rw [abs_neg];exact P.1) P.2 (by rwa [abs_neg])
  have f0 : Scaled r (A*e) (sig s) u v a d :=
    ⟨ha,hd,b.error h ha ra,by simpa [sub_eq_add_neg] using b.error h hd rd⟩
  have sm := b.small h
  let x := (a-d)/2
  let y := -(a+d)/(2*(A*e))
  have lx : 2*x=a-d := by unfold x;ring
  have ly : 2*(A*e)*y= -(a+d) := mul_div_cancel₀ _ (mul_pos two_pos sm.pos).ne'
  have m := magnitude sm.pos lx ly
  refine ⟨x,y,f0.ok b.rate sm lx ly P.2,?_⟩
  have h1 : 1+e*x-A*e^2*y=1+e*a := by
    conv_rhs => rw [← m.1]
    ring
  have h2 : 1-e*x-A*e^2*y=1+e*d := by
    conv_rhs => rw [← m.2]
    ring
  simp only [step,enc,h1,h2,ra,Prod.mk.injEq,true_and]
  linarith

theorem Bend.safe (b : Bend f r A) (h : Drive e) (m : box u v) :
    basin (enc A e u v).1 ∧ basin (enc A e u v).2 := by
  have sm := b.small h
  have p : |A*e*v| ≤ 1 := by
    rw [abs_mul,abs_of_pos sm.pos]
    linarith [mul_le_mul_of_nonneg_left m.wider.2 sm.pos.le,sm.hi]
  have x := abs_le.mp p
  have g := abs_le.mp m.1
  unfold enc
  change basin (1+e*u-A*e^2*v) ∧ basin (1-e*u-A*e^2*v)
  rw [show 1+e*u-A*e^2*v=1+e*(u-A*e*v) by ring,show 1-e*u-A*e^2*v=1+e*(-u-A*e*v) by ring]
  exact ⟨h.near (abs_le.mpr ⟨by linarith [g.1,x.2],by linarith [g.2,x.1]⟩),
    h.near (abs_le.mpr ⟨by linarith [g.2,x.2],by linarith [g.1,x.1]⟩)⟩

#print axioms Bend.criterion
end
end Mirror
