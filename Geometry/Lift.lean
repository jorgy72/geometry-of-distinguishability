import Geometry.Laws

/-! Profile matching in both directions. m address bits and s steering bits.
    Common probes are steering bits and gated reads of a single address bit.
    Each changed probe selects one parity of the steering bits. -/
namespace Twin
open Finset Prices

abbrev World (m s : ℕ) := Word m × Word s
abbrev Common (m s : ℕ) := Fin s ⊕ (Fin s × Fin m)
abbrev Probe (m s : ℕ) := Common m s ⊕ (Plus m ⊕ Minus m)
variable {m s : ℕ}

def parity (x : Word s) := pair x (fun _ => true)

def fixed (w : World m s) : Common m s → Bool
  | .inl j => w.2 j
  | .inr (j,k) => w.2 j && w.1 k

def test (u : Bool) (w : World m s) : Probe m s → Bool
  | .inl p => fixed w p
  | .inr (.inl c) => if parity w.2 = u then pos w.1 c else false
  | .inr (.inr c) => if parity w.2 = u then false else neg w.1 c

theorem t3_equal (x y z : World m s) : t3 (test false) x y z = t3 (test true) x y z := by
  have h := signed_identity x.1 y.1 z.1
  unfold mass at h
  simp only [t3,Fintype.sum_sum_type,test]
  congr 1
  cases a : parity x.2 <;> cases b : parity y.2 <;> cases c : parity z.2 <;>
    simp [Fintype.sum_sum_type,triple,yes] at h ⊢ <;> first | exact h | exact h.symm

theorem row3 : law 3 (@test m s false) (@test m s true) := all_three t3_equal

def touch : Probe m s → Option (Fin s)
  | .inl (.inl j) => some j
  | .inl (.inr (j,_)) => some j
  | .inr _ => none

theorem same_untouched (p : Probe m s) (i : Word m) (x : Word s)
    (j : Fin s) (unused : touch p ≠ some j) :
    test false (i,x) p = test true (i,toggle j x) p := by
  have flip : parity (toggle j x) = !(parity x) := by simp [parity,toggles]
  rcases p with ((a | ⟨a,b⟩) | (p | p))
  · simp [test,fixed,toggle,show a ≠ j by simpa [touch] using unused]
  · simp [test,fixed,toggle,show a ≠ j by simpa [touch] using unused]
  · simp [test,flip]
  · simp [test,flip]

def flipBit (j : Fin s) (w : World m s) : World m s :=
  (w.1,toggle j w.2)

theorem flip_inv (j : Fin s) : Function.Involutive (@flipBit m s j) := by
  intro w
  simp only [flipBit,invol j w.2]


theorem column_profile : law s (fun p w => @test m s false w p)
     (fun p w => @test m s true w p) := by
  classical
  apply by_perm
  intro x
  by_cases nothing : ∀ i, touch (x i) ≠ none
  · refine ⟨Equiv.refl _,fun w i => ?_⟩
    have hx := nothing i
    cases eq : x i <;> simp [eq,touch,test] at hx ⊢
  push_neg at nothing
  obtain ⟨i₀,h₀⟩ := nothing
  let used := (univ.erase i₀).image (fun i => touch (x i))
  have less : used.card < (univ.image (fun j : Fin s => some j)).card := by
    have inj : Function.Injective (fun j : Fin s => some j) := by intro a b h; exact Option.some.inj h
    rw [card_image_of_injective _ inj]
    exact lt_of_le_of_lt card_image_le (card_erase_lt_of_mem (mem_univ _))
  obtain ⟨j,hj⟩ : ∃ j : Fin s, some j ∉ used := by
    by_contra! all
    have sub : univ.image (fun j : Fin s => some j) ⊆ used := by
      intro v hv
      obtain ⟨k,_,rfl⟩ := mem_image.mp hv
      exact all k
    exact (Nat.not_le.mpr less) (card_le_card sub)
  refine ⟨Function.Involutive.toPerm _ (flip_inv j),fun w i => ?_⟩
  apply same_untouched
  by_cases h : i = i₀
  · simp [h,h₀]
  intro eq
  exact hj (mem_image.mpr ⟨i,mem_erase.mpr ⟨h,mem_univ _⟩,eq⟩)

#print axioms row3
#print axioms column_profile
end Twin
