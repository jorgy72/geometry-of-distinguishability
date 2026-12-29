import Geometry.Flight
/-! Forward cubic error bounds imply the robust pull-back inequalities. -/
namespace Mirror
noncomputable section
structure Small (t : ℝ) : Prop where
  pos : 0 < t
  hi : t ≤ 1/10000000

structure Scaled (r t s u v a b : ℝ) : Prop where
  fa : |a| ≤ 5
  fb : |b| ≤ 5
  left : |r*a-t*a^2+s-u+t*v| ≤ 3/1000*t
  right : |r*b-t*b^2-s+u+t*v| ≤ 3/1000*t

variable {r s t u v a b x y : ℝ}

theorem square_of_five {z : ℝ} (l : |z| ≤ 5) : z^2 ≤ 25 := by
  have h := abs_le.mp l
  nlinarith [h.1,h.2]

theorem Scaled.lateral (h : Scaled r t s u v a b) (ht : Small t) (hx : 2*x = a-b) :
    |r*x+s-u| ≤ 1/100000 := by
  have g : r*(2*x) = r*(a-b) := congrArg (r*·) hx
  have A := mul_le_mul_of_nonneg_left (square_of_five h.fa) ht.pos.le
  have B := mul_le_mul_of_nonneg_left (square_of_five h.fb) ht.pos.le
  have z := abs_le.mp h.left
  have w := abs_le.mp h.right
  refine abs_le.mpr ⟨?_,?_⟩
  · linarith [ht.hi,z.1,w.2,mul_nonneg ht.pos.le (sq_nonneg a)]
  · linarith [ht.hi,z.2,w.1,mul_nonneg ht.pos.le (sq_nonneg b)]

theorem Scaled.middle (h : Scaled r t s u v a b) (ht : Small t)
    (hy : 2*t*y = -(a+b)) :
    |r*y+(a^2+b^2)/2-v| ≤ 3/1000 := by
  have g : r*(2*t*y) = r*(-(a+b)) := congrArg (r*·) hy
  have z := abs_le.mp h.left
  have w := abs_le.mp h.right
  refine abs_le.mpr ⟨le_of_mul_le_mul_left ?_ ht.pos,le_of_mul_le_mul_left ?_ ht.pos⟩
  · linarith [z.2,w.2]
  · linarith [z.1,w.1]

theorem Scaled.short (h : Scaled r t s u v a b) (hr : Rate r) (ht : Small t)
    (hy : 2*t*y = -(a+b)) (hv : |v| ≤ 50) : |y| ≤ 100 := by
  have g := abs_le.mp (h.middle ht hy)
  have m := abs_le.mp hv
  apply hr.bound (by norm_num)
  · linarith [g.1,m.1,square_of_five h.fa,square_of_five h.fb]
  · linarith [g.2,m.2,sq_nonneg a,sq_nonneg b]

theorem Scaled.ok (h : Scaled r t s u v a b) (hr : Rate r) (ht : Small t)
    (hx : 2*x = a-b) (hy : 2*t*y = -(a+b)) (hv : |v| ≤ 50) :
    Pull r s u v x y := by
  have g := abs_le.mp (h.middle ht hy)
  have m := abs_le.mp (h.lateral ht hx)
  have r0 := h.short hr ht hy hv
  have b0 : |a+b| ≤ 1/1000 := by
    rw [← abs_neg (a+b),← hy,abs_mul,abs_of_pos (show 0 < 2*t by linarith [ht.pos])]
    linarith [mul_le_mul_of_nonneg_left r0 (show 0 ≤ 2*t by linarith [ht.pos]),ht.hi]
  have key : (a^2+b^2)/2=x^2+(a+b)^2/4 := by
    rw [show x=(a-b)/2 by linarith]; ring
  have w : (a+b)^2 ≤ 1/1000 := by
    have p := abs_le.mp b0
    nlinarith [p.1,p.2]
  exact ⟨by linarith [m.1],by linarith [m.2],by linarith [g.1],
    by linarith [g.2,sq_nonneg (a+b)]⟩

#print axioms Scaled.ok
end
end Mirror
