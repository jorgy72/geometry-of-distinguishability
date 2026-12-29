import Geometry.Signed
import Geometry.Moments

/-! Recover the full named joint law from three-fold intersections, including
    tuples with repetitions. The equivalence lemma is convenient for columns. -/

namespace Twin
open Finset Prices

variable {W Q : Type} [Fintype Q]

theorem by_perm {n : ℕ} {A B : W → Q → Bool}
    (swap : ∀ x : Fin n → W, ∃ e : Q ≃ Q, ∀ c i, A (x i) c = B (x i) (e c)) :
    law n A B := by
  intro x y
  obtain ⟨e,he⟩ := swap x
  rw [card_filter,card_filter]
  rw [← Equiv.sum_comp e (fun c => if (fun i => B (x i) c) = y then (1:ℕ) else 0)]
  exact sum_congr rfl fun c _ => by simp only [he]


def t3 (T : W → Q → Bool) (i j k : W) : ℤ :=
  ∑ c, triple (T i c) (T j c) (T k c)


private theorem reduced (A : W → Q → Bool) (i j k : W) (a b c : Bool) :
    (∑ x, (if A i x = a ∧ A j x = b ∧ A k x = c then (1:ℤ) else 0)) =
    let f := fun t => 1 - yes t
    let d := fun t => 2 * yes t - 1
    ((f a*f b*f c) * Fintype.card Q +
      (d a*f b*f c) * t3 A i i i +
      (f a*d b*f c) * t3 A j j j +
      (f a*f b*d c) * t3 A k k k +
      (d a*d b*f c) * t3 A i j j +
      (d a*f b*d c) * t3 A i k k +
      (f a*d b*d c) * t3 A j k k +
      (d a*d b*d c) * t3 A i j k) := by
  let f := fun t => 1 - yes t
  let d := fun t => 2 * yes t - 1
  have point (u v w : Bool) :
      (if u=a ∧ v=b ∧ w=c then (1:ℤ) else 0) =
      f a*f b*f c +
      (d a*f b*f c)*triple u u u + (f a*d b*f c)*triple v v v +
      (f a*f b*d c)*triple w w w + (d a*d b*f c)*triple u v v +
      (d a*f b*d c)*triple u w w + (f a*d b*d c)*triple v w w +
      (d a*d b*d c)*triple u v w := by
    have h (r s : Bool) : (if r=s then (1:ℤ) else 0) = f s + d s*yes r := by
      cases r <;> cases s <;> unfold f d <;> decide
    have prod : (if u=a ∧ v=b ∧ w=c then (1:ℤ) else 0) =
        (if u=a then (1:ℤ) else 0)*(if v=b then (1:ℤ) else 0)*(if w=c then (1:ℤ) else 0) := by
      by_cases h1 : u=a <;> by_cases h2 : v=b <;> by_cases h3 : w=c <;> simp [h1,h2,h3]
    rw [prod,h,h,h]
    cases u <;> cases v <;> cases w <;> simp [triple,yes] <;> ring
  simp only [point,sum_add_distrib,← mul_sum,t3,card_univ,sum_const,nsmul_eq_mul]
  dsimp [f,d]; ring

theorem all_three {A B : W → Q → Bool} (eq : ∀ i j k, t3 A i j k = t3 B i j k) :
    law 3 A B := by
  intro x y
  have charac (T : W → Q → Bool) (c : Q) :
      ((fun i => T (x i) c) = y) ↔
        (T (x 0) c = y 0 ∧ T (x 1) c = y 1 ∧ T (x 2) c = y 2) := by
    refine ⟨fun h => ⟨congrFun h 0,congrFun h 1,congrFun h 2⟩,fun h => ?_⟩
    funext i
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  have count (T : W → Q → Bool) :
      ((#{c | (fun i => T (x i) c) = y} : ℕ) : ℤ) =
      ∑ c, (if T (x 0) c = y 0 ∧ T (x 1) c = y 1 ∧ T (x 2) c = y 2 then (1:ℤ) else 0) := by
    rw [sum_boole]
    simp only [charac]
  apply Int.ofNat_inj.mp
  rw [count A,count B,reduced,reduced]
  simp only [eq]

#print axioms all_three
#print axioms by_perm
end Twin
