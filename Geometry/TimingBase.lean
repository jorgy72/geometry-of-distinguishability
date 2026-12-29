import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open Finset

/-! Integral coverage curves. The natural parameter is the number of
newly detected cases. Sets in an order have the cardinality of the time.
The two endpoints of a path are included. -/
namespace Timing
variable {P C : Type} [DecidableEq P] [DecidableEq C]

def score (S : P → Finset C) (x : Finset P) : ℕ := (x.biUnion S).card

def envelope (f : Finset P → ℕ) : Prop :=
  ∀ {x y : Finset P} {d : ℕ}, x ⊆ y →
    (∀ i ∈ y, i ∉ x → f (insert i x) ≤ f x + d) →
    f y ≤ f x + (y.card - x.card) * d

theorem coverage (S : P → Finset C) : envelope (score S) := by
  intro x y d sub bd
  let V (i : P) := S i \ x.biUnion S
  have v : ∀ i ∈ y \ x, (V i).card ≤ d := by
    intro i hi
    obtain ⟨yi,xi⟩ := mem_sdiff.mp hi
    have cap := bd i yi xi
    unfold score at cap
    rw [biUnion_insert] at cap
    have q : V i = (S i ∪ x.biUnion S) \ x.biUnion S := by
      ext a
      simp [V]
      tauto
    rw [q,card_sdiff (by exact subset_union_right)]
    omega
  have h : y.biUnion S \ x.biUnion S ⊆ (y \ x).biUnion V := by
    intro a ha
    obtain ⟨hay,hax⟩ := mem_sdiff.mp ha
    obtain ⟨i,hi,hh⟩ := mem_biUnion.mp hay
    exact mem_biUnion.mpr ⟨i,mem_sdiff.mpr ⟨hi,fun hx => hax
      (mem_biUnion.mpr ⟨i,hx,hh⟩)⟩,mem_sdiff.mpr ⟨hh,hax⟩⟩
  have u : x.biUnion S ⊆ y.biUnion S := by
    intro a ha
    obtain ⟨i,hi,hh⟩ := mem_biUnion.mp ha
    exact mem_biUnion.mpr ⟨i,sub hi,hh⟩
  have h' := (card_le_card h).trans
    (card_biUnion_le.trans (sum_le_sum v))
  rw [card_sdiff u,sum_const,nsmul_eq_mul,Nat.cast_id,card_sdiff sub] at h'
  unfold score
  omega

variable {f : Finset P → ℕ} {g : ℕ → ℕ} {n : ℕ}

/-- The upper targets are strictly increasing through the required horizon.
Attainment of every intermediate target separately is unnecessary here. -/
structure Curve (f : Finset P → ℕ) (g : ℕ → ℕ) (n : ℕ) : Prop where
  sub : envelope f
  zero : g 0 = 0
  rise : ∀ i < n, g i < g (i+1)
  cap : ∀ x, x.card ≤ n → f x ≤ g x.card

def Chord (g : ℕ → ℕ) (i j : ℕ) : Prop :=
  ∀ k, i ≤ k → k ≤ j → ∀ t : ℕ,
    g k ≤ g i + (k-i)*t ∨ g k + (j-k)*t ≤ g j

/-- A sequence of tight sets joining two given endpoints. -/
def Path (f : Finset P → ℕ) (g : ℕ → ℕ)
    (i j : ℕ) (x y : Finset P) : Prop :=
  ∃ a : ℕ → Finset P, a i = x ∧ a j = y ∧
    (∀ k, i ≤ k → k ≤ j → (a k).card = k ∧ f (a k) = g k) ∧
    ∀ u v, i ≤ u → u ≤ v → v ≤ j → a u ⊆ a v

omit [DecidableEq P]

theorem Path.merge {i j k : ℕ} {x y z : Finset P}
    (p : Path f g i j x y) (q : Path f g j k y z)
    (u : i ≤ j) (v : j ≤ k) : Path f g i k x z := by
  obtain ⟨a,ai,aj,ta,ma⟩ := p
  obtain ⟨b,bj,bk,tb,mb⟩ := q
  have h : a j = b j := aj.trans bj.symm
  refine ⟨fun t => if t ≤ j then a t else b t, by simpa [u] using ai, ?_, ?_, ?_⟩
  · by_cases t : k ≤ j
    · have e := Nat.le_antisymm t v
      subst k
      simpa [h] using bk
    simpa [t] using bk
  · intro r ir rk
    by_cases t : r ≤ j
    · simpa [t] using ta r ir t
    simpa [t] using tb r (by omega) rk
  intro l r il lr rk
  by_cases t : r ≤ j
  · simpa [t,lr.trans t] using ma l r il lr t
  by_cases s : l ≤ j
  · have w := ma l j il s le_rfl
    rw [h] at w
    simpa [s,t] using Subset.trans w (mb j r le_rfl (by omega) rk)
  simpa [s,t] using mb l r (by omega) lr rk

theorem Path.point {i : ℕ} {x : Finset P} (c : x.card=i) (h : f x=g i) :
    Path f g i i x x := by
  refine ⟨fun _ => x,rfl,rfl,?_,fun _ _ _ _ _ => Subset.rfl⟩
  intro k u v
  rw [Nat.le_antisymm v u]
  exact ⟨c,h⟩

theorem Path.edge {i : ℕ} {x y : Finset P} (cx : x.card=i) (cy : y.card=i+1)
    (fx : f x=g i) (fy : f y=g (i+1)) (s : x ⊆ y) :
    Path f g i (i+1) x y := by
  refine ⟨fun k => if k ≤ i then x else y,by simp,by simp,?_,?_⟩
  · intro k a b
    rcases (show k=i ∨ k=i+1 by omega) with rfl|rfl
    · simp [cx,fx]
    simp [cy,fy]
  intro u v a b c
  by_cases h : v ≤ i
  · simp [h,b.trans h]
  by_cases j : u ≤ i
  · simpa [h,j] using s
  simp [h,j]

end Timing
