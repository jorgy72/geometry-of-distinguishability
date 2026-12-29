import Geometry.Sigmoid
/-! Quantified inverse-cover criterion for a pair of scalar recurrences.
The bounds are deliberately wider than the calculated nonlinear errors. -/
namespace Mirror
noncomputable section
structure Rate (r : ℝ) : Prop where
  lo : 9795/10000 ≤ r
  hi : r ≤ 981/1000

structure Pull (r s u v x y : ℝ) : Prop where
  L : u-s-1/100000 ≤ r*x
  R : r*x ≤ u-s+1/100000
  B : v-1/200 ≤ r*y + x^2
  T : r*y + x^2 ≤ v+1/200

def box (u v : ℝ) : Prop := |u| ≤ 2 ∧ 30 ≤ v ∧ v ≤ 40
def wide (u v : ℝ) : Prop := |u| ≤ 3 ∧ |v| ≤ 50

variable {r s u v x y z w : ℝ}

theorem Rate.pos (a : Rate r) : 0 < r := by linarith [a.lo]

theorem Rate.sq (a : Rate r) : 959/1000 ≤ r^2 ∧ r^2 ≤ 963/1000 := by
  constructor
  · nlinarith [a.lo]
  · nlinarith [a.pos,a.hi]

theorem Rate.upper (a : Rate r) {c : ℝ} (c0 : 0 ≤ c)
    (p : r*x ≤ 9795/10000*c) : x ≤ c :=
  le_of_mul_le_mul_left (p.trans (mul_le_mul_of_nonneg_right a.lo c0)) a.pos

theorem Rate.lower (a : Rate r) {c : ℝ} (c0 : 0 ≤ c)
    (p : 981/1000*c ≤ r*x) : c ≤ x :=
  le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right a.hi c0).trans p) a.pos

theorem Rate.bound (a : Rate r) {c : ℝ} (c0 : 0 ≤ c)
    (p : -(9795/10000*c) ≤ r*x) (q : r*x ≤ 9795/10000*c) : |x| ≤ c := by
  refine a.upper c0 ?_
  rw [← abs_of_pos a.pos,← abs_mul]
  exact abs_le.mpr ⟨p,q⟩

theorem Rate.intermediate (a : Rate r) (b : Pull r s u v x y)
    (lv : 30 ≤ v) (hv : v ≤ 40) (small : |x| ≤ 3) : wide x y := by
  refine ⟨small, a.bound (by norm_num) ?_ ?_⟩
  · have c := abs_le.mp small
    nlinarith [b.B,c.1,c.2]
  · nlinarith [b.T,sq_nonneg x]

theorem Rate.back2 (a : Rate r) {t : ℝ} (b : Pull r s u v x y)
    (c : Pull r t x y z w) :
    v-1/100 ≤ r^2*w+(x^2+r*z^2) ∧ r^2*w+(x^2+r*z^2) ≤ v+1/100 := by
  constructor
  · linarith [a.hi,b.B,mul_le_mul_of_nonneg_left c.B a.pos.le]
  · linarith [a.hi,b.T,mul_le_mul_of_nonneg_left c.T a.pos.le]

theorem Rate.inside2 (a : Rate r) {t : ℝ} (b : Pull r s u v x y)
    (c : Pull r t x y z w) (small : |z| ≤ 2)
    (p : x^2+r*z^2+30*(963/1000) ≤ v-1/100)
    (q : v+1/100 ≤ x^2+r*z^2+40*(959/1000)) : box z w := by
  have f := a.back2 b c
  have pos := pow_pos a.pos 2
  refine ⟨small,le_of_mul_le_mul_left ?_ pos,le_of_mul_le_mul_left ?_ pos⟩
  · linarith [a.sq.2,f.1]
  · linarith [a.sq.1,f.2]

theorem Rate.inside1 (a : Rate r) (b : Pull r s u v x y) (small : |x| ≤ 2)
    (p : x^2+30*(981/1000) ≤ v-1/200)
    (q : v+1/200 ≤ x^2+40*(9795/10000)) : box x y :=
  ⟨small,a.lower (by norm_num) (by linarith [b.B]),a.upper (by norm_num) (by linarith [b.T])⟩

theorem Rate.bottom1 (a : Rate r) (b : Pull r 1 u v x y)
    (p : 0 ≤ u) (q : u ≤ 2) : |x| ≤ 1022/1000 := by
  apply a.bound (by norm_num)
  · linarith [b.L]
  · linarith [b.R]

theorem Rate.bottom2 (a : Rate r) (sx : |x| ≤ 1022/1000)
    (l : x-1-1/100000 ≤ r*z) (h : r*z ≤ x-1+1/100000)
    (hx : 0 ≤ x) : x^2+z^2 ≤ 109/100 := by
  have one := mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr h)
  have two := mul_nonneg hx (sub_nonneg.mpr (abs_le.mp sx).2)
  have thr := mul_le_mul_of_nonneg_right a.sq.1 (sq_nonneg z)
  nlinarith only [one,two,thr,hx,(abs_le.mp sx).2]

theorem Rate.bottom (a : Rate r) {t : ℝ} (b : Pull r 1 u v x y)
    (c : Pull r t x y z w) (sx : |x| ≤ 1022/1000) (lv : 30 ≤ v) (hv : v ≤ 38)
    (sg : (t=1 ∧ 0 ≤ x) ∨ (t = -1 ∧ x ≤ 0)) : box z w := by
  have S : x^2+z^2 ≤ 109/100 := by
    rcases sg with ⟨rfl,e⟩|⟨rfl,e⟩
    · exact a.bottom2 sx c.L c.R e
    · simpa using a.bottom2 (x:=-x) (z:=-z) (by rwa [abs_neg]) (by linarith [c.R])
        (by linarith [c.L]) (by linarith)
  apply a.inside2 b c
  · exact abs_le.mpr ⟨by nlinarith [sq_nonneg x],by nlinarith [sq_nonneg x]⟩
  · linarith [mul_le_mul_of_nonneg_right a.hi (sq_nonneg z),sq_nonneg z]
  · linarith [mul_nonneg a.pos.le (sq_nonneg z),sq_nonneg x]

theorem Rate.upper1 (a : Rate r) (b : Pull r (-1) u v x y)
    (l : 0 ≤ u) (h : u ≤ 8/10) (lv : 38 ≤ v) (hv : v ≤ 40) : box x y := by
  have p : 1 ≤ x := a.lower (by norm_num) (by linarith [b.L])
  have q : x ≤ 2 := a.upper (by norm_num) (by linarith [b.R])
  exact a.inside1 b (abs_le.mpr ⟨by linarith,q⟩) (by nlinarith) (by nlinarith)

theorem Rate.upper4 (a : Rate r) (b : Pull r 1 u v x y)
    (l : 19/10 ≤ u) (h : u ≤ 2) (lv : 38 ≤ v) (hv : v ≤ 40) : box x y := by
  have p : 917/1000 ≤ x := a.lower (by norm_num) (by linarith [b.L])
  have q : x ≤ 2 := a.upper (by norm_num) (by linarith [b.R])
  exact a.inside1 b (abs_le.mpr ⟨by linarith,q⟩) (by nlinarith) (by nlinarith)

theorem Rate.upper2 (a : Rate r) (b : Pull r (-1) u v x y)
    (c : Pull r 1 x y z w)
    (l : 8/10 ≤ u) (h : u ≤ 14/10) (lv : 38 ≤ v) (hv : v ≤ 40) : box z w := by
  have p : 18/10 ≤ x := a.lower (by norm_num) (by linarith [b.L])
  have q : x ≤ 246/100 := a.upper (by norm_num) (by linarith [b.R])
  have f : 0 ≤ z := a.lower (by norm_num) (by linarith [c.L])
  have g : z ≤ 15/10 := a.upper (by norm_num) (by linarith [c.R])
  apply a.inside2 b c (abs_le.mpr ⟨by linarith,by linarith⟩)
  · nlinarith [mul_le_mul_of_nonneg_right a.hi (sq_nonneg z)]
  · nlinarith [mul_nonneg a.pos.le (sq_nonneg z)]

theorem Rate.upper3 (a : Rate r) (b : Pull r 1 u v x y)
    (c : Pull r (-1) x y z w)
    (l : 14/10 ≤ u) (h : u ≤ 19/10) (lv : 38 ≤ v) (hv : v ≤ 40) : box z w := by
  have p : 4/10 ≤ x := a.lower (by norm_num) (by linarith [b.L])
  have q : x ≤ 92/100 := a.upper (by norm_num) (by linarith [b.R])
  have f : 14/10 ≤ z := a.lower (by norm_num) (by linarith [c.L])
  have g : z ≤ 2 := a.upper (by norm_num) (by linarith [c.R])
  apply a.inside2 b c (abs_le.mpr ⟨by linarith,g⟩)
  · nlinarith [mul_le_mul_of_nonneg_right a.hi (sq_nonneg z)]
  · nlinarith [mul_le_mul_of_nonneg_right a.lo (sq_nonneg z)]

end
end Mirror
