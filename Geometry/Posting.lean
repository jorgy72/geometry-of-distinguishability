import Geometry.SquareScore
/-! Explicitly place the two special labels at a prescribed gap. -/
open Finset
namespace Timing

def valSet {n : ℕ} (x : Finset (Fin n)) := x.map Fin.valEmbedding

theorem val_sub {n : ℕ} (x : Finset (Fin n)) : valSet x ⊆ range n := by
  intro i h
  obtain ⟨j,_,rfl⟩ := mem_map.mp h
  exact mem_range.mpr j.isLt

theorem val_card {n : ℕ} (x : Finset (Fin n)) : (valSet x).card = x.card :=
  card_map _

theorem val_score {n : ℕ} {C : Type} [DecidableEq C]
    (S : ℕ → Finset C) (x : Finset (Fin n)) :
    score (fun i : Fin n => S i.val) x = score S (valSet x) := by
  unfold score
  congr 1
  ext w
  simp only [mem_biUnion,valSet,mem_map]
  constructor
  · rintro ⟨i,h,r⟩
    exact ⟨_,⟨i,h,rfl⟩,r⟩
  rintro ⟨_,⟨i,h,rfl⟩,r⟩
  exact ⟨i,h,r⟩

def limit (n : ℕ) (x : Finset ℕ) :=
  (x ∩ range n).attachFin (n:=n) (fun _ h => mem_range.mp (mem_inter.mp h).2)

theorem val_limit {n : ℕ} {x : Finset ℕ} (h : x ⊆ range n) :
    valSet (limit n x)=x := by
  rw [valSet,limit,map_valEmbedding_attachFin,inter_eq_left.mpr h]

namespace Box

def bought (r k : ℕ) : Finset ℕ :=
  if k<r then ((range (k+2)).erase 0).erase 1
  else if k=r then (range (k+1)).erase 1
  else range k

variable {r m n e k : ℕ}

theorem purchase (p : 1 ≤ r) :
    (bought r k).card = k ∧ apart (bought r k) = if k=r then 1 else 0 := by
  unfold bought
  split
  · rename_i h
    constructor
    · rw [card_erase_of_mem,card_erase_of_mem,card_range]
      · omega
      · simp
      simp
    simp [apart,h.ne]
  split
  · rename_i eq; subst k
    constructor
    · rw [card_erase_of_mem,card_range]
      · omega
      simp; omega
    simp [apart]
  rename_i h u
  simp [apart,show 0<k by omega,show 1<k by omega,u]

theorem nesting {a b : ℕ} (p : 1 ≤ r) (ab : a ≤ b) :
    bought r a ⊆ bought r b := by
  intro i hi
  unfold bought at hi ⊢
  split_ifs at hi ⊢ <;> simp only [mem_erase,mem_range] at * <;> omega

theorem purchase_sub (_p : 1 ≤ r) (q : r<m) (b : m≤n) (h : k≤n) :
    bought r k ⊆ range n := by
  intro i hi
  unfold bought at hi
  split_ifs at hi <;> simp only [mem_erase,mem_range] at hi <;>
    apply mem_range.mpr <;> omega

def actual (m n e : ℕ) (i : Fin n) := vote m n e i.val
def stage (n r k : ℕ) : Finset (Fin n) := limit n (bought r k)

theorem stage_law (p : 1 ≤ r) (q : r<m) (b : m≤n) (h : k≤n) :
    (stage n r k).card=k ∧
    score (actual m n e) (stage n r k) + (if k=r then 1 else 0) = target m n e k := by
  have sub := purchase_sub p q b h
  have s : bought r k ⊆ range m ∨ range m ⊆ bought r k := by
    by_cases lt : k≤m
    · exact Or.inl (purchase_sub p q le_rfl lt)
    right
    rw [bought,if_neg (by omega),if_neg (by omega)]
    exact range_subset.mpr (by omega)
  obtain ⟨c,d⟩ := purchase (k:=k) p
  unfold actual stage
  rw [← val_card, val_score, val_limit sub, ← d]
  have v := exact_cost (e:=e) (by omega : 2≤m) b sub s
  rw [c] at v
  exact ⟨c,v⟩

theorem stage_order (p : 1 ≤ r) (q : r<m) (b : m≤n) :
    Order (score (actual m n e)) (target m n e) n (stage n r) := by
  refine ⟨fun _ h => (stage_law (e:=e) p q b h).1,?_,?_⟩
  · intro i j ij jn
    unfold stage
    apply (map_subset_map (f:=Fin.valEmbedding)).mp
    change valSet _ ⊆ valSet _
    rw [val_limit (purchase_sub p q b (ij.trans jn)),
        val_limit (purchase_sub p q b jn)]
    exact nesting p ij
  have := (stage_law (e:=e) p q b le_rfl).2
  simpa [show n ≠ r by omega] using this

end Box
end Timing
