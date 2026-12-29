import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Equiv.Basic

/-!
Counting step for Blind. V is the common vertex type. Each undirected
edge is represented by its two ordered arcs. We prove the result for
arbitrary ordered arc families, including repetitions. The inputs are
local permutation certificates. The existence of these certificates
for the graph construction and its optimal-order analysis are on paper.
-/

namespace Marked
open Finset Fintype
variable {V W B E F X : Type}

/-- Equal up to replacing either of the named terminals by the other. -/
def Same (u v a b : V) : Prop := a=b ∨ (a=u ∧ b=v) ∨ (a=v ∧ b=u)

theorem sameValue {u v a b : V} {x : V → X} (h : x u=x v)
    (r : Same u v a b) : x a=x b := by
  rcases r with e|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact congrArg x e
  · exact h
  · exact h.symm

/-- A local permutation realizing the comparison, with no color assumption.
    Only the equality of two terminal colors will be used. -/
structure Moves (term : W × B → V) (A : E → V × V) (D : F → V × V) where
  inject : Function.Injective term
  perm : W → B → B → Equiv.Perm V
  twice : ∀ w i j, i≠j → Function.Involutive (perm w i j)
  fixes : ∀ w i j, i≠j → ∀ t, Same (term (w,i)) (term (w,j))
    (term t) (perm w i j (term t))
  edges : ∀ w i j, i≠j → ∃ f : E ≃ F, ∀ e,
    Same (term (w,i)) (term (w,j)) (A e).1 (perm w i j (D (f e)).1) ∧
    Same (term (w,i)) (term (w,j)) (A e).2 (perm w i j (D (f e)).2)

def Collision (x : W × B → X) : Prop :=
  ∃ t : W × B × B, t.2.1 ≠ t.2.2 ∧ x (t.1,t.2.1) = x (t.1,t.2.2)

section
variable [DecidableEq X]

def outside [Fintype V] (O : Finset X) (x : V → X) : ℕ :=
  #{v | x v ∉ O}

theorem repeatState [Fintype V] [Fintype W] [Fintype B]
    {term : W × B → V} (hT : Function.Injective term)
    (O : Finset X) (x : V → X)
    (small : outside O x < Fintype.card W * (Fintype.card B - O.card)) :
    Collision (x ∘ term) := by
  classical
  by_contra bad
  let pack : W × B → (W × ↥O) ⊕ {v : V // x v ∉ O} :=
    fun t => if h : x (term t) ∈ O then Sum.inl (t.1,⟨x (term t),h⟩)
      else Sum.inr ⟨term t,h⟩
  have hinj : Function.Injective pack := by
    rintro ⟨w,i⟩ ⟨v,j⟩ e
    dsimp [pack] at e
    split at e <;> split at e <;> simp at e
    · obtain ⟨h,k⟩ := e
      subst v
      have eq : i=j := by
        by_contra ne
        exact bad ⟨(w,i,j),ne,k⟩
      rw [eq]
    · exact hT e
  have bound := Fintype.card_le_of_injective pack hinj
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_coe,
    Fintype.card_subtype] at bound
  rw [outside,Nat.mul_sub] at small
  omega

end

variable {term : W × B → V} {A : E → V × V} {D : F → V × V}

namespace Moves
variable (M : Moves term A D)
include M

noncomputable def choose (a : W × B → X) : Equiv.Perm V := by
  classical
  exact if h : Collision a then M.perm (Classical.choose h).1
    (Classical.choose h).2.1 (Classical.choose h).2.2 else Equiv.refl V

noncomputable def move (x : V → X) := x ∘ M.choose (x ∘ term)

theorem keep (x : V → X) : M.move x ∘ term=x ∘ term := by
  classical
  funext t
  unfold move choose
  by_cases h : Collision (x ∘ term)
  · rw [dif_pos h]
    obtain ⟨ne,eq⟩ := Classical.choose_spec h
    exact (sameValue (x:=x) eq (M.fixes _ _ _ ne t)).symm
  · rw [dif_neg h]
    rfl

theorem back : Function.Involutive (M.move (X:=X)) := by
  classical
  intro x
  change (M.move x) ∘ M.choose (M.move x ∘ term) = x
  rw [M.keep]
  unfold move choose
  by_cases h : Collision (x ∘ term)
  · rw [dif_pos h]
    funext a
    exact congrArg x (M.twice _ _ _ (Classical.choose_spec h).1 a)
  · rw [dif_neg h]; rfl

end Moves

section
variable [DecidableEq X]

def vertices [Fintype V] (x : V → X) (j : X) :=
  ∑ v : V, if x v = j then (1:ℕ) else 0

def arcs [Fintype E] (A : E → V × V) (x : V → X) (j k : X) :=
  ∑ e : E, if x (A e).1 = j ∧ x (A e).2 = k then (1:ℕ) else 0

theorem vertices_move [Fintype V] (M : Moves term A D) (x : V → X) :
    vertices (M.move x)=vertices x := by
  funext j
  exact Equiv.sum_comp (M.choose (x ∘ term)) (fun v => if x v=j then (1:ℕ) else 0)

theorem outside_move [Fintype V] (M : Moves term A D) (x : V → X) (O : Finset X) :
    outside O (M.move x) = outside O x := by
  let h : {v : V // M.move x v ∉ O} ≃ {v : V // x v ∉ O} :=
    Equiv.subtypeEquiv (M.choose (x ∘ term)) (fun _ => Iff.rfl)
  simpa only [Fintype.card_subtype,outside] using Fintype.card_congr h

theorem arcs_move [Fintype E] [Fintype F] (M : Moves term A D) (x : V → X)
    (h : Collision (x ∘ term)) : arcs A x = arcs D (M.move x) := by
  classical
  obtain ⟨ne,eq⟩ := Classical.choose_spec h
  obtain ⟨f,he⟩ := M.edges _ _ _ ne
  funext j k
  unfold arcs Moves.move Moves.choose
  rw [dif_pos h]
  apply Fintype.sum_equiv f
  intro e
  simp only [Function.comp_apply]
  rw [sameValue (x:=x) eq (he e).1,sameValue (x:=x) eq (he e).2]

/-- Count all colorings with specified vertex counts and arc counts
    using exactly p vertices outside the designated ordinary colors.
    Set the other color counts to one for individually marked observations. -/
noncomputable def coefficient [Fintype V] [Fintype E] [Fintype X] [DecidableEq V]
    (A : E → V × V) (O : Finset X) (p : ℕ) (n : X → ℕ) (m : X → X → ℕ) :=
  ∑ x : V → X, if outside O x=p ∧ vertices x=n ∧ arcs A x=m then (1:ℕ) else 0

theorem equalCoefficients [Fintype V] [Fintype W] [Fintype B] [Fintype E] [Fintype F]
    [Fintype X] [DecidableEq V] (M : Moves term A D) (O : Finset X) (p : ℕ)
    (n : X → ℕ) (m : X → X → ℕ)
    (small : p < Fintype.card W * (Fintype.card B - O.card)) :
    coefficient A O p n m = coefficient D O p n m := by
  unfold coefficient
  apply Fintype.sum_bijective M.move M.back.bijective
  intro x
  rw [vertices_move, outside_move]
  by_cases h : outside O x=p
  · rw [arcs_move M x (repeatState M.inject O x (h.symm ▸ small))]
  · simp [h]

end
#print axioms repeatState
#print axioms equalCoefficients
end Marked
