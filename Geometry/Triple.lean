import Geometry.Attain
/-! The remaining case. Three primary tests each have two cases.
A special test touches one from each group and wins only at size one. -/
namespace Timing
namespace Triple
open Finset

def layers (x y z : Finset ℕ) : Finset Box.Cell :=
  (x ×ˢ {0}) ∪ (y ×ˢ {1}) ∪ (z ×ˢ {2})

def cases (n e : ℕ) := layers (range n) (range 3) (range e)
def vote (n e i : ℕ) :=
  layers ({i} ∩ range n) (if i=n then range 3 else {i} ∩ range 3) (range e)
def actual (n e : ℕ) (i : Fin (n+1)) := vote n e i.val
def target (e k : ℕ) := if k=0 then 0 else k + min k 3 + e + (if k=1 then 1 else 0)

theorem total (x y z : Finset ℕ) : (layers x y z).card=x.card+y.card+z.card := by
  have p : Disjoint (x ×ˢ ({0}:Finset ℕ)) (y ×ˢ ({1}:Finset ℕ)) := by
    rw [disjoint_left]
    simp
  have q : Disjoint (x ×ˢ ({0}:Finset ℕ) ∪ y ×ˢ {1}) (z ×ˢ ({2}:Finset ℕ)) := by
    rw [disjoint_left]
    rintro ⟨i,j⟩ a b
    simp at a b
    omega
  rw [layers,card_union_of_disjoint q,card_union_of_disjoint p]
  simp

variable {n e k : ℕ} {x : Finset ℕ}

theorem size : (cases n e).card=n+3+e := by simp [cases,total]

theorem valid (i : Fin (n+1)) : actual n e i ⊆ cases n e := by
  intro a h
  simp only [actual,vote,cases,layers,mem_union,mem_product,mem_inter] at h ⊢
  rcases h with (⟨⟨_,l⟩,r⟩|⟨l,r⟩)|q
  · exact Or.inl (Or.inl ⟨l,r⟩)
  · refine Or.inl (Or.inr ⟨?_,r⟩)
    split at l
    · exact l
    exact (mem_inter.mp l).2
  exact Or.inr q

theorem decomposition (u : x.Nonempty) : x.biUnion (vote n e) =
    layers (x ∩ range n) (if n ∈ x then range 3 else x ∩ range 3) (range e) := by
  ext ⟨i,j⟩
  simp only [mem_biUnion,vote,layers,mem_union,mem_product,mem_inter,mem_singleton]
  constructor
  · rintro ⟨p,px,(⟨⟨rfl,a⟩,b⟩|⟨a,b⟩)|⟨a,b⟩⟩
    · exact Or.inl (Or.inl ⟨⟨px,a⟩,b⟩)
    · refine Or.inl (Or.inr ⟨?_,b⟩)
      by_cases h : p=n
      · subst p; simpa [px] using a
      simp [h] at a
      obtain ⟨rfl,w⟩ := a
      split <;> simp [px,w]
    exact Or.inr ⟨a,b⟩
  rintro ((⟨⟨v,w⟩,b⟩|⟨a,b⟩)|⟨a,b⟩)
  · exact ⟨i,v,Or.inl (Or.inl ⟨⟨rfl,w⟩,b⟩)⟩
  · split at a
    · rename_i nh
      exact ⟨n,nh,Or.inl (Or.inr ⟨by simpa using a,b⟩)⟩
    rename_i nh
    obtain ⟨v,w⟩ := mem_inter.mp a
    have ne : i≠n := fun h => nh (h ▸ v)
    exact ⟨i,v,Or.inl (Or.inr ⟨by simp [ne,w],b⟩)⟩
  obtain ⟨i,v⟩ := u
  exact ⟨i,v,Or.inr ⟨a,b⟩⟩

theorem count (u : x.Nonempty) :
    score (vote n e) x = (x ∩ range n).card +
      (if n ∈ x then 3 else (x ∩ range 3).card) + e := by
  rw [score,decomposition u,total]
  split <;> simp

theorem cap : score (vote n e) x ≤ target e x.card := by
  by_cases z : x=∅
  · simp [z,score,target]
  have p := nonempty_iff_ne_empty.mpr z
  rw [count p,target,if_neg (card_ne_zero.mpr p)]
  have t := card_pos.mpr p
  by_cases w : n ∈ x
  · have c : (x ∩ range n).card < x.card := by
      apply card_lt_card
      refine ⟨inter_subset_left,fun s => ?_⟩
      have z := (mem_inter.mp (s w)).2
      simp at z
    rw [if_pos w]
    split <;> omega
  rw [if_neg w]
  have d : (x ∩ range n).card ≤ x.card := card_le_card inter_subset_left
  have r : (x ∩ range 3).card ≤ min x.card 3 :=
    le_min (card_le_card inter_subset_left) (by simpa using (card_le_card (inter_subset_right (s₁:=x) (s₂:=range 3))))
  omega

def chosen (n k : ℕ) := limit (n+1) (range k)

theorem choice (h : k≤n) :
    (chosen n k).card=k ∧
    score (actual n e) (chosen n k) + (if k=1 then 1 else 0) = target e k := by
  have u : range k ⊆ range (n+1) := range_subset.mpr (by omega)
  unfold chosen actual
  rw [← val_card,val_score,val_limit u,card_range]
  refine ⟨rfl,?_⟩
  by_cases z : k=0
  · simp [z,score,target]
  have t : (range k ∩ range 3).card=min k 3 := by
    by_cases l : k ≤ 3
    · rw [inter_eq_left.mpr (range_subset.mpr l),card_range,min_eq_left l]
    rw [inter_eq_right.mpr (range_subset.mpr (by omega)),card_range,min_eq_right (by omega)]
  rw [count ⟨0,mem_range.mpr (by omega)⟩,t,inter_eq_left.mpr (range_subset.mpr h)]
  simp [target,z,show ¬ n<k by omega]

end Triple
end Timing
