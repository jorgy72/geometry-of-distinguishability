import Geometry.Profiles
namespace Simple
open Finset Prices Twin

abbrev Hidden (m s : ℕ) := State m s × Bool
abbrev Menu (m s : ℕ) := Option (Test m s)

variable {m s : ℕ} (D : Codes m)

def pad (u : Bool) (x : Hidden m s) : Menu m s → Bool
  | none => x.2
  | some q => table D u x.1 q ^^ x.2

theorem balanced (u : Bool) (p : Menu m s) :
    2 * #{x | pad D u x p = true} = Fintype.card (Hidden m s) := by
  have one (w : State m s) :
      ∑ b : Bool, (if pad D u (w,b) p then (1:ℕ) else 0) = 1 := by
    rw [Fintype.sum_bool]
    cases p with
    | none => rfl
    | some p =>
      simp only [pad]
      by_cases he : table D u w p = true <;> simp [he]
  simp only [card_filter,Fintype.sum_prod_type,one,sum_const,card_univ,
    smul_eq_mul,Hidden,Fintype.card_prod,Fintype.card_bool]
  ring

theorem rows : law 3 (@pad m s D false) (pad D true) := by
  intro x y
  let f (i : Fin 3) := (x i).1
  let g (i : Fin 3) := y i ^^ (x i).2
  have counts (u : Bool) :
      #{p | (fun i => pad D u (x i) p) = y} =
      (if (fun i => (x i).2) = y then 1 else 0) +
      #{q | (fun i => table D u (f i) q) = g} := by
    have eq (q : Test m s) :
        ((fun i => pad D u (x i) (some q)) = y) ↔
         ((fun i => table D u (f i) q) = g) := by
      simp only [funext_iff,pad,f,g]
      apply forall_congr'
      intro i
      cases table D u (x i).1 q <;> cases (x i).2 <;> cases y i <;> decide
    rw [card_filter,card_filter,Fintype.sum_option]
    simp only [eq]
    rfl
  rw [counts,counts,profile3 D f g]


def role : Menu m s → Option (Fin s)
  | some (.inl (.inl (.inl j))) => some j
  | some (.inl (.inl (.inr (j,_)))) => some j
  | _ => none

def changes : Menu m s → Bool
  | some (.inr _) => true
  | _ => false

def move (j : Fin s) : State m s → State m s
  | .inl w => .inl (flipBit j w)
  | .inr y => .inr y

def rev (j : Fin s) (x : Hidden m s) : Hidden m s := (move j x.1,x.2)

theorem rev_inv (j : Fin s) : Function.Involutive (@rev m s j) := by
  rintro ⟨v,b⟩
  cases v <;> simp [rev,move,flip_inv j _]

theorem kept (p : Menu m s) (x : Hidden m s) (h : changes p ≠ true) :
    pad D false x p = pad D true x p := by
  rcases p with _|(_|_) <;> simp [changes,pad,table] at h ⊢

theorem move_entry (v : Principal m s) (a : Base m) (j : Fin s) (u : Bool) :
    entry v u a = entry (flipBit j v) (!u) a := by
  have h : parity (toggle j v.2) = !(parity v.2) := by simp [parity,toggles]
  rcases a with (⟨a,b⟩|(_|(⟨⟨_,_⟩,_⟩|_))) <;>
    simp [flipBit,entry,h]

theorem swap (p : Menu m s) (x : Hidden m s) (j : Fin s) (h : role p ≠ some j) :
    pad D false x p = pad D true (rev j x) p := by
  rcases x with ⟨w,b⟩
  rcases p with _|(plain | gate)
  · rfl
  · rcases plain with ((a|⟨a,l⟩)|q)
    · have neq : a ≠ j := by simpa [role] using h
      cases w <;> simp [pad,rev,table,move,common,fixed,flipBit,toggle,neq]
    · have neq : a ≠ j := by simpa [role] using h
      cases w <;> simp [pad,rev,table,move,common,fixed,flipBit,toggle,neq]
    · cases w <;> cases q <;> rfl
  · rcases gate with (a|⟨k,t⟩) <;> cases w <;>
      simp [pad,rev,table,move,response,pre,hue,bright,← move_entry]
    exact move_entry _ _ j false

theorem columns :
    law s (fun p x => @pad m s D false x p) (fun p x => pad D true x p) := by
  classical
  apply by_perm
  intro x
  by_cases nothing : ∀ i, changes (x i) ≠ true
  · exact ⟨Equiv.refl _,fun w i => kept D (x i) w (nothing i)⟩
  push_neg at nothing
  obtain ⟨i₀,h₀⟩ := nothing
  let used := (univ.erase i₀).image (fun i => role (x i))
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
  refine ⟨Function.Involutive.toPerm _ (rev_inv j),fun w i => ?_⟩
  apply swap
  by_cases h : i = i₀
  · subst i
    rcases eq : x i₀ with _|(_|_) <;> simp [eq,changes,role] at h₀ ⊢
  intro eq
  exact hj (mem_image.mpr ⟨i,mem_erase.mpr ⟨h,mem_univ _⟩,eq⟩)

#print axioms balanced
#print axioms columns
#print axioms rows
end Simple
