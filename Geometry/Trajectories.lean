import Geometry.Marked
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
Finite trajectories of states on the graph. We prove equality for any
observable depending on the vertex and ordered-edge trajectory counts
below a bound on the total number of changes in closed histories.
-/
namespace Marked
open Finset Fintype

variable {V E F W B X R Z : Type}

def fee [DecidableEq Z] (a : Z) : List Z → Z → ℕ
  | [], b => if a=b then 0 else 1
  | c :: cs, b => (if a=c then 0 else 1) + fee c cs b

theorem from_to [DecidableEq Z] (a b : Z) (cs : List Z) :
    (if a=b then 0 else 1) ≤ fee a cs b := by
  induction cs generalizing a with
  | nil => simp [fee]
  | cons c l ih =>
    rw [fee]
    by_cases h : a=c
    · subst a;simpa using ih c
    · rw [if_neg h]; split <;> omega

theorem via [DecidableEq Z] (a b z : Z) {l : List Z} (mem : z ∈ l) :
    (if a=z then 0 else 1) + (if z=b then 0 else 1) ≤ fee a l b := by
  induction l generalizing a with
  | nil => simp at mem
  | cons c l ih =>
    rw [fee]
    rcases List.mem_cons.mp mem with eq|h
    · subst z;exact Nat.add_le_add_left (from_to c b l) _
    · have v := ih c h
      by_cases j : a=c
      · subst a;simpa using v
      · rw [if_neg j]
        apply Nat.le_trans _ (Nat.add_le_add_left v _)
        split <;> omega

section
variable [DecidableEq X] [Fintype V]
def effort (cost : X → ℕ) (x : V → X) := ∑ a, cost (x a)

theorem minimumEffort (O : Finset X) (cost : X → ℕ)
    (h : ∀ z, z ∉ O → 2 ≤ cost z) (x : V → X) :
    2 * outside O x ≤ effort cost x := by
  have h1 : (∑ v : V, if x v ∉ O then (2:ℕ) else 0) ≤ ∑ v : V, cost (x v) := by
    apply sum_le_sum
    intro v _
    split
    · exact h (x v) (by assumption)
    · exact Nat.zero_le _
  rw [← sum_filter, sum_const_nat (m:=2) (by intro a ha; rfl),Nat.mul_comm] at h1
  exact h1

variable [Fintype B] [Fintype W] [Fintype X] [DecidableEq V]
    [Fintype E] [Fintype F]
    {term : W × B → V} {A : E → V × V} {D : F → V × V}

theorem equalSums {L : Type} [AddCommMonoid L] (M : Moves term A D)
    (O : Finset X) (cost : X → ℕ) (h : ∀ z, z ∉ O → 2 ≤ cost z)
    (j : ℕ) (small : j < 2 * (Fintype.card W * (Fintype.card B - O.card)))
    (observe : (X → ℕ) → (X → X → ℕ) → L) :
    (∑ x : V → X, if effort cost x=j then observe (vertices x) (arcs A x) else 0)
      = ∑ x : V → X, if effort cost x=j then observe (vertices x) (arcs D x) else 0 := by
  apply Fintype.sum_bijective M.move M.back.bijective
  intro x
  have a : effort cost (M.move x) = effort cost x :=
    Equiv.sum_comp (M.choose (x ∘ term)) (fun v => cost (x v))
  rw [a,vertices_move]
  by_cases g : effort cost x=j
  · have b := minimumEffort O cost h x
    have good : outside O x < Fintype.card W * (Fintype.card B - O.card) := by omega
    rw [arcs_move M x (repeatState M.inject O x good)]
  · simp [g]
end

section
variable [Fintype R] [DecidableEq R] [Fintype Z] [DecidableEq Z]
    [Fintype V] [DecidableEq V] [Fintype B] [Fintype W] [Fintype E] [Fintype F]
    {term : W × B → V} {A : E → V × V} {D : F → V × V}

def changes (start : R) (times : List R) (y : R → Z) :=
  fee (y start) (times.map y) (y start)

theorem closedHistories {L : Type} [AddCommMonoid L] (M : Moves term A D)
    (start : R) (times : List R) (all : ∀ t : R, t ∈ times)
    (j : ℕ) (small : j < 2 * (Fintype.card W * (Fintype.card B - Fintype.card Z)))
    (observe : ((R → Z) → ℕ) → ((R → Z) → (R → Z) → ℕ) → L) :
    (∑ x : V → R → Z, if effort (changes start times) x=j then
        observe (vertices x) (arcs A x) else 0)
     = ∑ x : V → R → Z, if effort (changes start times) x=j then
        observe (vertices x) (arcs D x) else 0 := by
  let O : Finset (R → Z) := Finset.univ.image (fun z (_ : R) => z)
  have H : O.card ≤ Fintype.card Z := le_trans card_image_le (le_of_eq card_univ)
  apply equalSums M O
  · intro y hy
    have ex : ∃ t, y t ≠ y start := by
      by_contra ne
      exact hy (mem_image.mpr ⟨y start,mem_univ _,funext (fun i =>
        (Classical.byContradiction fun bad => ne ⟨i,bad⟩).symm)⟩)
    obtain ⟨t,ht⟩ := ex
    have a := via (y start) (y start) (y t)
        (l:=times.map y) (List.mem_map.mpr ⟨t,all t,rfl⟩)
    simpa [changes,ht,Ne.symm ht] using a
  · exact lt_of_lt_of_le small (Nat.mul_le_mul_left 2
       (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left H _)))
end
#print axioms closedHistories
end Marked
