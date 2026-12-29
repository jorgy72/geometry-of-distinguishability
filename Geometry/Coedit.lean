import Geometry.Sigmoid
/-!
The projection lemma in the three-coordinate two-write experiment.
Use arguments already multiplied by the recurrent coefficient h.
The challenge t is allowed to have either sign.
-/
open Real
noncomputable section
namespace Coedit

def score (a x z t : ℝ) := tanh (a-z-t) - tanh (x-z+t) + tanh t

def Pass (p q x z t : ℝ) :=
  |tanh t| ≤ score p x z t ∧ score q x z t ≤ -|tanh t|

def Window (p q x t : ℝ) :=
  q + |t| ≤ x + t ∧ x + t ≤ p - |t|

private theorem gap {u v t : ℝ} (ht : 0 ≤ t)
    (hc : 2 * tanh t ≤ tanh u - tanh v) : 2*t ≤ u-v := by
  have pos := Dials.increasing.monotone ht
  rw [tanh_zero] at pos
  have order : 0 ≤ tanh u - tanh v := by linarith
  have a : v ≤ u := Dials.increasing.le_iff_le.mp (sub_nonneg.mp order)
  have b := Dials.centered u v
  rw [abs_of_nonneg order,abs_of_nonneg (sub_nonneg.mpr a)] at b
  have c : t ≤ (u-v)/2 := Dials.increasing.le_iff_le.mp (by linarith)
  linarith

theorem projection {p q x z t : ℝ} (r : Pass p q x z t) : Window p q x t := by
  rcases r with ⟨upper,lower⟩
  unfold score at upper lower
  unfold Window
  rcases le_total 0 t with ht|ht
  · have pos := Dials.increasing.monotone ht
    rw [tanh_zero] at pos
    rw [abs_of_nonneg pos] at upper lower
    rw [abs_of_nonneg ht]
    have same : x-z+t ≤ p-z-t := Dials.increasing.le_iff_le.mp (by linarith)
    have other := gap (u := x-z+t) (v := q-z-t) ht (by linarith)
    constructor <;> linarith
  · have neg := Dials.increasing.monotone ht
    rw [tanh_zero] at neg
    rw [abs_of_nonpos neg] at upper lower
    rw [abs_of_nonpos ht]
    have same : q-z-t ≤ x-z+t := Dials.increasing.le_iff_le.mp (by linarith)
    have other := gap (u := p-z-t) (v := x-z+t) (neg_nonneg.mpr ht)
      (by rw [tanh_neg]; linarith)
    constructor <;> linarith

theorem diagonal (p q x t : ℝ) : Pass p q x x t ↔ Window p q x t := by
  constructor
  · exact projection
  rintro ⟨lo,hi⟩
  unfold Pass score
  simp only [sub_self,zero_add,sub_add_cancel, Dials.abs_tanh,← tanh_neg]
  constructor
  · exact Dials.increasing.monotone (by linarith)
  · exact Dials.increasing.monotone (by linarith)

theorem duplicate {p q x z t : ℝ} (r : Pass p q x z t) : Pass p q x x t :=
  (diagonal p q x t).mpr (projection r)

theorem menu (S : Set ℝ) (p q t : ℝ) :
    (∃ x ∈ S, ∃ z ∈ S, Pass p q x z t) ↔ ∃ x ∈ S, Window p q x t := by
  constructor
  · rintro ⟨x,hx,z,_,r⟩
    exact ⟨x,hx,projection r⟩
  · rintro ⟨x,hx,r⟩
    exact ⟨x,hx,x,hx,(diagonal p q x t).mpr r⟩

theorem translate (p q x t : ℝ) :
    Pass p q x x t ↔ Pass p q (x+2*t) (x+2*t) (-t) := by
  rw [diagonal,diagonal]
  unfold Window
  rw [abs_neg,show x+2*t+ -t=x+t by ring]

theorem aim (a b x t : ℝ) (ht : 0 ≤ t) :
    (∃ z, Pass (b+2*t) a x z t) ↔ a ≤ x ∧ x ≤ b := by
  constructor
  · rintro ⟨z,hz⟩
    have w := projection hz
    unfold Window at w
    rw [abs_of_nonneg ht] at w
    constructor <;> linarith [w.1,w.2]
  · rintro ⟨lo,hi⟩
    refine ⟨x,(diagonal _ _ _ _).mpr ?_⟩
    unfold Window
    rw [abs_of_nonneg ht]
    constructor <;> linarith

theorem unscaled (p q x t h : ℝ) (hh : 0 < h) :
    (∃ z, Pass (h*p) (h*q) (h*x) (h*z) t) ↔
      q + |t|/h ≤ x + t/h ∧ x + t/h ≤ p - |t|/h := by
  have equiv : Window (h*p) (h*q) (h*x) t ↔
      q + |t|/h ≤ x + t/h ∧ x + t/h ≤ p - |t|/h := by
    unfold Window
    have scale (u v : ℝ) : u ≤ v ↔ h*u ≤ h*v :=
      (mul_le_mul_iff_of_pos_left hh).symm
    rw [scale (q + |t|/h) (x + t/h), scale (x + t/h) (p - |t|/h)]
    simp only [mul_add,mul_sub,mul_div_cancel₀ _ hh.ne']
  rw [← equiv]
  constructor
  · rintro ⟨z,hz⟩
    exact projection hz
  · exact fun w => ⟨x,(diagonal _ _ _ _).mpr w⟩

end Coedit
