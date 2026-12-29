import Geometry.Lift
import Mathlib.Algebra.BigOperators.Fin

open Twin Prices Finset

/-! Seven variants of a sparse probe. A marker sees the entire block,
    no variants, or the variants using one of three banks. -/
namespace Simple
abbrev Pattern := Fin 5
abbrev Mask := Fin 7
abbrev Bank := Fin 3
def tag (b : Bank) : Pattern := ⟨b.val+1,by omega⟩

def vis (l : Pattern) (a : Mask) : Bool :=
  if l=0 then true else
  if l=1 then decide (a=0 ∨ a=2 ∨ a=4 ∨ a=6) else
  if l=2 then decide (a=1 ∨ a=2 ∨ a=5 ∨ a=6) else
  if l=3 then decide (a=3 ∨ a=4 ∨ a=5 ∨ a=6) else false

def flip (a : Mask) : Bool := decide (a=2 ∨ a=4 ∨ a=5)

theorem mix : ∀ l h : Pattern,
    (∑ u : Mask, ((if flip u then (-1:ℤ) else 1) * yes (vis l u) * yes (vis h u))) =
    yes (decide (l=0)) * yes (decide (h=0)) := by
  intro l h
  simp only [Mask,Fin.sum_univ_succ]
  fin_cases l <;> fin_cases h <;> decide

theorem allMask (a : Mask) : vis 0 a = true := by simp [vis]

theorem noMask (a : Mask) : vis 4 a = false := by rfl
theorem active (a : Mask) : ∃ i, vis (tag i) a = true := by
  fin_cases a
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨0,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨0,rfl⟩
theorem unique_mask :
    ∀ a b : Mask, (∀ i, vis (tag i) a = vis (tag i) b) → a=b := by
  have showThree : ∀ a b : Mask,
      vis (tag 0) a = vis (tag 0) b → vis (tag 1) a = vis (tag 1) b →
      vis (tag 2) a = vis (tag 2) b → a=b := by
    intro a b
    fin_cases a <;> fin_cases b <;> decide
  exact fun a b eq => showThree a b (eq 0) (eq 1) (eq 2)
theorem tag_ne (i : Bank) : tag i ≠ 0 := by fin_cases i <;> decide


abbrev Idx (m : ℕ) := Word (m+2)
abbrev Bits (m : ℕ) := Fin (2*m+6)
abbrev Slot (m : ℕ) := Bank × Bits m
abbrev Sparse (m : ℕ) :=
    (Idx m × Word m) ⊕ (((Idx m × Bool) × Word m) ⊕ Idx m)
abbrev Dense (m : ℕ) := Idx m × Bool
abbrev Base (m : ℕ) := Dense m ⊕ Sparse m

def top (m : ℕ) : Idx m := fun _ => true

structure Codes (m : ℕ) where
  slot : Idx m → Option (Slot m)
  present : ∀ a : Slot m, ∃ y, y ≠ top m ∧ slot y = some a
  sig : Sparse m → Bits m → Bool
  distinct : Function.Injective sig
  nz : ∀ k, ∃ b, sig k b = true


variable {m s : ℕ}

theorem number_sparse (m) :
    Fintype.card (Sparse m) = 12*(2^m)^2 + 4*2^m := by
  simp [Sparse,Idx,Word,Fintype.card_fun,pow_add]
  ring

theorem space (m : ℕ) (hm : 5 ≤ m) : 3*(2*m+6)+1 ≤ 2^(m+2) := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [show n+1+2=n+2+1 by omega,pow_succ]
    omega


theorem enough (m : ℕ) : Fintype.card (Sparse m) + 1 ≤ 2^(2*m+6) := by
  rw [number_sparse,pow_add,mul_comm 2 m,pow_mul]
  have one : 1 ≤ 2^m := Nat.one_le_pow m 2 (by decide)
  norm_num
  nlinarith

theorem make_codes (m : ℕ) (hm : 5 ≤ m) : Nonempty (Codes m) := by
  classical
  let Y := {y : Idx m // y ≠ top m}
  have hc : Fintype.card (Slot m) ≤ Fintype.card Y := by
    unfold Y
    rw [Fintype.card_subtype_compl (fun y : Idx m => y = top m)]
    simp [Slot,Idx,Word,Bank,Bits,Fintype.card_fun]
    have := space m hm
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  let G := {f : Bits m → Bool // f ≠ (fun _ => false)}
  have hd : Fintype.card (Sparse m) ≤ Fintype.card G := by
    unfold G
    rw [Fintype.card_subtype_compl (fun f : Bits m → Bool => f = (fun _ => false))]
    have := enough m
    simp [Bits,Fintype.card_fun] at this ⊢
    omega
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hd
  let label (a : Slot m) : Idx m := (e a).val
  have inj : Function.Injective label := fun _ _ h => e.injective (Subtype.ext h)
  let f (y : Idx m) : Option (Slot m) := some (Function.invFun label y)
  refine ⟨⟨f,fun a => ⟨label a,(e a).property,?_⟩,fun k => (g k).val,?_,?_⟩⟩
  · exact congrArg some (Function.leftInverse_invFun inj a)
  · exact fun _ _ h => g.injective (Subtype.ext h)
  · intro k
    by_contra h
    apply (g k).property
    funext b
    cases eq : (g k).val b with
    | true => exact (h ⟨b,eq⟩).elim
    | false => rfl

variable (D : Codes m)

def shade (k : Sparse m) (y : Idx m) : Pattern :=
  if y = top m then 0 else
  match D.slot y with
    | none => 4
    | some (b,v) => if D.sig k v then tag b else 4

theorem shade_zero (k : Sparse m) (y : Idx m) : (shade D k y = 0) ↔ y = top m := by
  by_cases eq : y = top m
  · simp [shade,eq]
  unfold shade
  simp only [eq,if_false]
  cases D.slot y with
  | none => simp
  | some ab =>
    cases hs : D.sig k ab.2 <;> simp [hs,tag_ne]

theorem find_bit (b : Bank) (v : Bits m) : ∃ y : Idx m, y ≠ top m ∧
    ∀ k u, vis (shade D k y) u = (vis (tag b) u && D.sig k v) := by
  obtain ⟨y,hy,eq⟩ := D.present (b,v)
  refine ⟨y,hy,fun k u => ?_⟩
  cases h : D.sig k v <;> simp [shade,hy,eq,h,noMask]

theorem exists_pos (k : Sparse m) (u : Mask) :
    ∃ y : Idx m, y ≠ top m ∧ vis (shade D k y) u = true := by
  obtain ⟨b,h⟩ := active u
  obtain ⟨v,hv⟩ := D.nz k
  obtain ⟨y,ne,eq⟩ := find_bit D b v
  exact ⟨y,ne,by simp [eq,h,hv]⟩

theorem marked_distinct {k t : Sparse m} {u w : Mask}
    (eq : ∀ y, vis (shade D k y) u = vis (shade D t y) w) :
    k=t ∧ u=w := by
  have all (b : Bank) (v : Bits m) :
      (vis (tag b) u && D.sig k v) = (vis (tag b) w && D.sig t v) := by
    obtain ⟨y,_,e⟩ := find_bit D b v
    exact (e k u).symm.trans ((eq y).trans (e t w))
  obtain ⟨b,hb⟩ := active u
  obtain ⟨v,hv⟩ := D.nz k
  have hw : vis (tag b) w = true := by
    have := all b v
    simp [hb,hv] at this
    exact this.1
  have kt : k=t := D.distinct (funext fun i => by simpa [hb,hw] using all b i)
  subst t
  exact ⟨rfl,unique_mask u w (fun i => by simpa [hv] using all i v)⟩

#print axioms make_codes
#print axioms marked_distinct
end Simple
