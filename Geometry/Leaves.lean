import Geometry.Trees
/-! Counting distinguishable subsets. All bounds are on arbitrary adaptive trees.
    A group is a set of labels sharing an address. -/
open Finset Prices
namespace Leaves
def G : ℕ → ℕ → ℕ
  | 0, g => if g=0 then 0 else 1
  | d+1, g => G d g + min g (2^d)

def H (d g : ℕ) := G d g + (g-1)

@[simp] theorem gzero (d : ℕ) : G d 0 = 0 := by
  induction d <;> simp [G, *]

theorem gpos {g : ℕ} (h : 0 < g) (d : ℕ) : 1 ≤ G d g := by
  induction d with
  | zero => simp [G,Nat.ne_of_gt h]
  | succ d ih => rw [G]; exact ih.trans (Nat.le_add_right _ _)

theorem gstep (d x y : ℕ) : G d x + G d y ≤ G (d+1) (x+y) := by
  induction d with
  | zero => simp only [G,pow_zero]; split_ifs <;> omega
  | succ d ih =>
    rw [G,G,G]
    rw [pow_succ]
    omega

theorem hstep (d x y : ℕ) (h : 0 < x+y) : H d x + H d y + 1 ≤ H (d+1) (x+y) := by
  unfold H
  have p := Nat.one_le_pow d 2 (by decide)
  have g := gstep d x y
  by_cases a : x=0
  · subst x; simp only [gzero,Nat.zero_add]; rw [G]; omega
  by_cases b : y=0
  · subst y; simp only [gzero,Nat.add_zero]; rw [G]; omega
  omega

theorem big (d g : ℕ) (h : 2^d ≤ g) : G d g = 2^d := by
  induction d with
  | zero => simp only [G,pow_zero] at *; split <;> omega
  | succ d ih =>
    rw [pow_succ] at h
    rw [G,pow_succ,ih (by omega)]
    omega

variable {W Q Y : Type} {A : W → Q → Bool} {group : W → Y} {S : Finset W} {d : ℕ}

theorem sub_tree (t : Tree A S d) {R : Finset W} (h : R ⊆ S) : Tree A R d :=
  narrow A t id Function.injective_id R (fun _ hi => h hi)

def Plain (A : W → Q → Bool) (group : W → Y) (S : Finset W) :=
  ∀ c, ∃ f : Y → Bool, (S.filter fun i => A i c ≠ f (group i)).card ≤ 1

theorem plain_sub (hyp : Plain A group S) {R : Finset W} (h : R ⊆ S) : Plain A group R := by
  intro c
  obtain ⟨f,hf⟩ := hyp c
  exact ⟨f,(card_le_card (filter_subset_filter _ h)).trans hf⟩

theorem plain (t : Tree A S d) (hyp : Plain A group S)
    (F : Finset Y) (contain : ∀ i ∈ S, group i ∈ F) : S.card ≤ H d F.card := by
  induction d generalizing S F with
  | zero =>
    have h : S.card ≤ 1 := by simpa using capacity A t
    rcases eq_empty_or_nonempty S with e|⟨u,hu⟩
    · simp [e]
    have := gpos (card_pos.mpr (show F.Nonempty from ⟨_,contain u hu⟩)) 0
    unfold H
    omega
  | succ d ih =>
    cases t with
    | leaf h =>
      rcases eq_empty_or_nonempty S with e|⟨u,hu⟩
      · simp [e]
      have := gpos (card_pos.mpr (show F.Nonempty from ⟨_,contain u hu⟩)) (d+1)
      unfold H
      omega
    | step q go =>
      rcases eq_empty_or_nonempty S with e|⟨u,hu⟩
      · simp [e]
      obtain ⟨f,hf⟩ := hyp q
      let R := S.filter fun i => A i q = f (group i)
      let block := fun b => F.filter fun y => f y = b
      have bound (b : Bool) : (part A R q b).card ≤ H d (block b).card := by
        have sub : part A R q b ⊆ part A S q b :=
          filter_subset_filter _ (filter_subset _ _)
        have cl : ∀ i ∈ part A R q b, group i ∈ block b := by
          intro i hi
          obtain ⟨hs,e⟩ := mem_filter.mp hi
          obtain ⟨hh,k⟩ := mem_filter.mp hs
          exact mem_filter.mpr ⟨contain i hh,k.symm.trans e⟩
        exact ih (sub_tree (go b) sub)
          (plain_sub hyp (fun i hi => (mem_filter.mp (mem_filter.mp hi).1).1)) _ cl
      have a := bound false
      have b := bound true
      have n := total_parts A R q false
      have k : (block false).card + (block true).card = F.card := by
        exact total_parts (fun i (_ : Unit) => f i) F () false
      have fp := card_pos.mpr (show F.Nonempty from ⟨_,contain u hu⟩)
      have z := hstep d (block false).card (block true).card (by omega)
      rw [k] at z
      have mass : R.card + (S.filter fun i => A i q ≠ f (group i)).card = S.card :=
        filter_card_add_filter_neg_card_eq_card _
      simp only [Bool.not_false] at n
      omega

/-- A test may be a pure group cut. Otherwise it is a group cut, padded
    with a hidden bit, with exceptions on at most one label in one group. -/
def Padded (A : W → Q → Bool) (group : W → Y) (pad : W → Bool) :=
  ∀ c, (∃ f : Y → Bool, ∀ i, A i c = f (group i)) ∨
    ∃ f : Y → Bool, ∀ i j,
      A i c ≠ (f (group i) ^^ pad i) → A j c ≠ (f (group j) ^^ pad j) →
      group i = group j ∧ (pad i = pad j → i=j)

variable {pad : W → Bool}
theorem known_pad (hyp : Padded A group pad) (f : Y → Bool)
    (even : ∀ i ∈ S, pad i = f (group i)) : Plain A group S := by
  intro c
  rcases hyp c with ⟨g,hg⟩ | ⟨g,hg⟩
  · exact ⟨g, by simp [hg]⟩
  refine ⟨fun y => g y ^^ f y,card_le_one.mpr ?_⟩
  intro i hi j hj
  obtain ⟨si,mi⟩ := mem_filter.mp hi
  obtain ⟨sj,mj⟩ := mem_filter.mp hj
  have a := even i si
  have b := even j sj
  obtain ⟨eq,r⟩ := hg i j (by rwa [a]) (by rwa [b])
  exact r (by rw [a,b,eq])

theorem flip_symm {a b c : Bool} : a = (b ^^ c) ↔ c = (b ^^ a) := by
  cases a <;> cases b <;> cases c <;> decide

theorem padded (hyp : Padded A group pad) (t : Tree A S d)
    (F : Finset Y) (contain : ∀ i ∈ S, group i ∈ F) : S.card ≤ 2*G d F.card := by
  induction t generalizing F with
  | @leaf S d h =>
    rcases eq_empty_or_nonempty S with e|⟨u,hu⟩
    · simp [e]
    have := gpos (card_pos.mpr (show F.Nonempty from ⟨_,contain u hu⟩)) d
    omega
  | @step S d q go ih =>
    have n := total_parts A S q false
    simp only [Bool.not_false] at n
    rcases hyp q with ⟨f,hf⟩|⟨f,hf⟩
    · let block := fun b => F.filter fun y => f y = b
      have split (b : Bool) : (part A S q b).card ≤ 2*G d (block b).card := by
        refine ih b (block b) ?_
        intro i hi
        obtain ⟨hs,e⟩ := mem_filter.mp hi
        exact mem_filter.mpr ⟨contain i hs,(hf i).symm.trans e⟩
      have sum : (block false).card + (block true).card = F.card :=
        total_parts (fun i (_ : Unit) => f i) F () false
      have gg := gstep d (block false).card (block true).card
      rw [sum] at gg
      have a := split false
      have b := split true
      omega
    by_cases many : 2^d ≤ F.card
    · have cap := capacity A (Tree.step q go)
      rw [pow_succ] at cap
      rw [G,big d F.card many]
      have := Nat.one_le_pow d 2 (by decide)
      omega
    rcases eq_empty_or_nonempty S with e|⟨u,hu⟩
    · simp [e]
    have fp := card_pos.mpr (show F.Nonempty from ⟨_,contain u hu⟩)
    have split (b : Bool) : (part A S q b).card ≤ G (d+1) F.card := by
      let P := part A S q b
      let good := fun i => A i q = (f (group i) ^^ pad i)
      let R := P.filter good
      have small : (P.filter fun i => ¬good i).card ≤ 1 := by
        apply card_le_one.mpr
        intro i hi j hj
        obtain ⟨si,mi⟩ := mem_filter.mp hi
        obtain ⟨sj,mj⟩ := mem_filter.mp hj
        obtain ⟨e,c⟩ := hf i j mi mj
        apply c
        have eq : A i q = A j q := (mem_filter.mp si).2.trans (mem_filter.mp sj).2.symm
        unfold good at mi mj
        rw [eq,e] at mi
        cases h : pad i <;> cases k : pad j <;>
          simp only [h,k] at mi mj ⊢ <;> first | rfl | revert mi mj; cases A j q <;> cases f (group j) <;> decide
      have total : R.card + (P.filter fun i => ¬good i).card = P.card :=
        filter_card_add_filter_neg_card_eq_card good
      have known : Plain A group R := by
        apply known_pad hyp (fun y => f y ^^ b)
        intro i hi
        obtain ⟨si,mi⟩ := mem_filter.mp hi
        rw [← (mem_filter.mp si).2]
        exact flip_symm.mp mi
      have goodTree : Tree A R d := sub_tree (go b) (filter_subset _ _)
      have m := plain goodTree known F (fun i hi => contain i (mem_filter.mp (mem_filter.mp hi).1).1)
      unfold H at m
      change P.card ≤ _
      rw [G]
      omega
    have a := split false
    have b := split true
    omega

#print axioms padded
end Leaves
