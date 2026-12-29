import Geometry.ResolutionRing
/-! Inverting the linear map whose i-th output omits the i-th input. -/
namespace Mirror
noncomputable section
open Finset
variable {d : ℕ} {D G u : ℝ} {g f : Fin d → ℝ}
def avg (f : Fin d → ℝ) := (∑ i, f i)/((d:ℝ)-1)
def offset (f : Fin d → ℝ) (i : Fin d) := avg f-f i
def remaining (f : Fin d → ℝ) (i : Fin d) := (∑ j, f j)-f i
def bounded (D : ℝ) (f : Fin d → ℝ) := ∀ i, 0 ≤ f i ∧ f i ≤ D/2

theorem avg_sum (s : 2 ≤ d) (f : Fin d → ℝ) :
    (∑ i, offset f i) = avg f := by
  have t : (2:ℝ) ≤ d := Nat.ofNat_le_cast.mpr s
  have v : (d:ℝ)-1 ≠ 0 := by linarith
  have r : ((d:ℝ)-1)*avg f = ∑ i, f i := mul_div_cancel₀ _ v
  simp only [offset,sum_sub_distrib,sum_const,card_fin,nsmul_eq_mul]
  linarith

theorem avg_bounds (s : 2 ≤ d) (m : 0 < D) (b : bounded D f) :
    0 ≤ avg f ∧ avg f ≤ D := by
  have t : (2:ℝ) ≤ d := Nat.ofNat_le_cast.mpr s
  have w : 0 < (d:ℝ)-1 := by linarith
  have e : (∑ i, f i) ≤ ∑ _ : Fin d, D/2 :=
    sum_le_sum (fun i _ => (b i).2)
  simp only [sum_const,card_fin,nsmul_eq_mul] at e
  unfold avg
  exact ⟨div_nonneg (sum_nonneg (fun i _ => (b i).1)) w.le,
    (div_le_iff₀ w).mpr (by linarith [mul_le_mul_of_nonneg_right t m.le])⟩

theorem placed (s : 2 ≤ d) (m : 0 < D) (b : bounded D f) (i : Fin d) :
    |G+offset f i-G| ≤ D ∧ |G-offset f i-G| ≤ D := by
  obtain ⟨l,h⟩ := avg_bounds s m b
  obtain ⟨r,t⟩ := b i
  unfold offset
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith

theorem remaining_up (s : 2 ≤ d) (G : ℝ) (f : Fin d → ℝ) (i : Fin d) :
    remaining (fun j => G+offset f j) i = ((d:ℝ)-1)*G + f i := by
  simp only [remaining,sum_add_distrib,avg_sum s,sum_const,card_fin,nsmul_eq_mul]
  unfold offset
  ring

theorem remaining_down (s : 2 ≤ d) (G : ℝ) (f : Fin d → ℝ) (i : Fin d) :
    remaining (fun j => G-offset f j) i = ((d:ℝ)-1)*G - f i := by
  simp only [remaining,sum_sub_distrib,avg_sum s,sum_const,card_fin,nsmul_eq_mul]
  unfold offset
  ring

theorem total_error (m : ∀ i, |g i-f i| ≤ u) :
    |(∑ i, g i)-(∑ i, f i)| ≤ (d:ℝ)*u := by
  rw [← sum_sub_distrib,show (d:ℝ)*u=(∑ _ : Fin d, u) by simp]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => m i)

theorem omitted_error (s : 2 ≤ d) (m : ∀ i, |g i-f i| ≤ u) (i : Fin d) :
    |remaining g i-remaining f i| ≤ 2*((d:ℝ)*u) := by
  have w : (2:ℝ) ≤ d := Nat.ofNat_le_cast.mpr s
  have l := (abs_nonneg _).trans (m i)
  have p := mul_le_mul_of_nonneg_right w l
  obtain ⟨t,r⟩ := abs_le.mp (total_error m)
  obtain ⟨x,y⟩ := abs_le.mp (m i)
  unfold remaining
  exact abs_le.mpr ⟨by linarith,by linarith⟩

#print axioms omitted_error
end
end Mirror
