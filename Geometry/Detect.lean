import Geometry.Checkpoints
/-! Main statement specialized to finite tables, given the retuned
maxima and a certificate of the minimum covering size. -/
open Finset
namespace Timing
variable {P C : Type} [DecidableEq P] [DecidableEq C]
variable {S : P → Finset C} {g : ℕ → ℕ} {n : ℕ}

/-- Cases are labels in the finite set W. Repeated detection profiles
are allowed. The first two hypotheses state the retuned optimum exactly. -/
structure Table (S : P → Finset C) (W : Finset C) (g : ℕ → ℕ) (n : ℕ) : Prop where
  cap : ∀ x : Finset P, x.card ≤ n → score S x ≤ g x.card
  hit : ∀ i ≤ n, ∃ x, x.card=i ∧ score S x=g i
  valid : ∀ p, S p ⊆ W
  done : g n = W.card
  smaller : ∀ k<n, g k < W.card

variable {W : Finset C}

theorem Table.more (D : Table S W g n) {x : Finset P}
    (s : score S x < W.card) :
    ∃ a, a ∉ x ∧ score S x < score S (insert a x) := by
  obtain ⟨y,_,z⟩ := D.hit n le_rfl
  by_contra h
  have h' : score S (x ∪ y) ≤ score S x + ((x ∪ y).card-x.card)*0 := by
    apply coverage S subset_union_left
    intro a _ ax
    simpa only [Nat.add_zero] using
      (le_of_not_gt fun t => h ⟨a,ax,t⟩ : score S (insert a x) ≤ score S x)
  have sub : y.biUnion S ⊆ (x ∪ y).biUnion S := by
    intro c hc
    obtain ⟨i,hi,k⟩ := mem_biUnion.mp hc
    exact mem_biUnion.mpr ⟨i,mem_union_right _ hi,k⟩
  have v : score S y ≤ score S (x ∪ y) := card_le_card sub
  rw [D.done] at z
  omega

theorem Table.curve (D : Table S W g n) : Curve (score S) g n := by
  refine ⟨coverage S,?_,?_,D.cap⟩
  · obtain ⟨x,c,h⟩ := D.hit 0 (Nat.zero_le _)
    rw [← h,card_eq_zero.mp c]
    simp [score]
  intro i hi
  obtain ⟨x,c,h⟩ := D.hit i hi.le
  obtain ⟨a,u,v⟩ := D.more (x:=x) (by rw [h]; exact D.smaller i hi)
  have r : (insert a x).card=i+1 := by rw [card_insert_of_not_mem u,c]
  have b := D.cap (insert a x) (by omega)
  rw [r] at b
  omega

theorem Table.finish (D : Table S W g n) {i : ℕ} (h : i ≤ n)
    {x : Finset P} (c : x.card=i) (v : score S x=g i)
    (flat : g i + (n-i) = g n) :
    ∃ y, Path (score S) g i n x y := by
  induction h using Nat.decreasingInduction generalizing x with
  | self => exact ⟨x,Path.point c v⟩
  | of_succ k kn ih =>
    obtain ⟨a,e,m⟩ := D.more (x:=x) (by rw [v]; exact D.smaller k kn)
    have d : (insert a x).card=k+1 := by rw [card_insert_of_not_mem e,c]
    have cap := D.cap (insert a x) (by omega)
    rw [d] at cap
    have u := D.curve.gain (i:=k+1) kn le_rfl
    have p : score S (insert a x)=g (k+1) := by omega
    obtain ⟨y,w⟩ := ih d p (by omega)
    exact ⟨y, (Path.edge c d v p (subset_insert _ _)).merge w (by omega) kn⟩

theorem Table.three (D : Table S W g n) (pos : 0<n)
    (bad : ¬ Perfect (score S) g n) : n+3 ≤ W.card := by
  by_contra loss
  apply bad
  have F := D.curve
  have small : g n ≤ n+2 := by rw [D.done]; omega
  obtain ⟨i,b,m,l⟩ := support g n
  have u := F.left_chord (by omega) b l
  have r := F.right_chord m
  have empty : score S ∅=g 0 := by simp [score,F.zero]
  by_cases h : i=0
  · subst i
    obtain ⟨y,c,v⟩ := D.hit n le_rfl
    exact ⟨y,F.bridge pos.le le_rfl (empty_subset _) card_empty c empty v r⟩
  have w := l 0 (by omega)
  rw [F.zero] at w
  have := F.gain b le_rfl
  obtain ⟨x,c,v⟩ := D.hit i b
  have L := F.bridge (Nat.zero_le _) b (empty_subset _) card_empty c empty v u
  obtain ⟨y,Y⟩ := D.finish b c v (by omega)
  exact ⟨y,L.merge Y (Nat.zero_le _) b⟩

/-- If every ordering of every minimum cover fails somewhere,
a short fixed list of times exposes failure on every ordering. -/
theorem Table.checkpoints (D : Table S W g n) (pos : 0<n)
    (bad : ¬ Perfect (score S) g n) :
    n+3 ≤ W.card ∧
    ∃ B : Finset ℕ, (∀ k ∈ B, 0<k ∧ k<n) ∧ n+B.card*(B.card+1) ≤ W.card ∧
      ∀ a, Order (score S) g n a → ∃ k ∈ B, score S (a k) < g k := by
  have z := D.three pos bad
  refine ⟨z,?_⟩
  rw [← D.done]
  exact D.curve.unavoidable pos (by rw [D.done]; omega) bad

#print axioms Timing.Table.checkpoints
end Timing
