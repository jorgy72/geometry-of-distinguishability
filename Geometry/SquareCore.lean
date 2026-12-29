import Geometry.Detect
import Mathlib.Data.Finset.Fin
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat
/-! Explicit finite tables for the matching lower bound on the number
of budgets. The m by m square has ordered pair cases. The two ordered
pairs joining 0,1 are detected by just their first endpoint. -/
open Finset
namespace Timing
namespace Box

abbrev Cell := ℕ × ℕ
def grid (m n e : ℕ) : Finset Cell :=
  (range m ×ˢ range m) ∪ (Ico m (n+e) ×ˢ {0})

def vote (m n e i : ℕ) : Finset Cell :=
  (grid m n e).filter (fun p => n ≤ p.1 ∨ i=p.1 ∨
    (p.1 < m ∧ i=p.2 ∧ ¬ ((p.1=0 ∧ p.2=1) ∨ (p.1=1 ∧ p.2=0))))

def apart (x : Finset ℕ) : ℕ :=
  if 0 ∈ x then (if 1 ∈ x then 0 else 1) else (if 1 ∈ x then 1 else 0)

def miss (m n : ℕ) (x : Finset ℕ) : Finset Cell :=
  ((range m \ x) ×ˢ (range m \ x)) ∪ ((Ico m n \ x) ×ˢ {0})

variable {m n e : ℕ} {x : Finset ℕ}

theorem grid_size (h : m≤n) : (grid m n e).card = m*m+(n-m)+e := by
  have d : Disjoint (range m ×ˢ range m) (Ico m (n+e) ×ˢ {0}) := by
    rw [disjoint_left]
    simp only [mem_product,mem_range,mem_Ico]
    rintro ⟨i,j⟩
    simp only
    omega
  unfold grid
  rw [card_union_of_disjoint d,card_product,card_product,card_range,
      card_singleton,Nat.card_Ico,mul_one]
  omega

theorem miss_size :
    (miss m n x).card = (range m \ x).card*(range m \ x).card +
       (Ico m n \ x).card := by
  unfold miss
  rw [card_union_of_disjoint,card_product,card_product,card_singleton,mul_one]
  rw [disjoint_left]
  rintro ⟨i,j⟩ a b
  simp only [mem_product,mem_range,mem_Ico,mem_sdiff] at a b
  omega

theorem seen {i j : ℕ} (u : x.Nonempty) :
    (i,j) ∈ x.biUnion (vote m n e) ↔ (i,j) ∈ grid m n e ∧
      (n ≤ i ∨ i ∈ x ∨ (i < m ∧ j ∈ x ∧ ¬ ((i=0 ∧ j=1) ∨ (i=1 ∧ j=0)))) := by
  simp only [mem_biUnion,vote,mem_filter]
  constructor
  · rintro ⟨k,kx,h,w|w|⟨a,b,c⟩⟩
    · exact ⟨h,Or.inl w⟩
    · subst k; exact ⟨h,Or.inr (Or.inl kx)⟩
    · subst k; exact ⟨h,Or.inr (Or.inr ⟨a,kx,c⟩)⟩
  rintro ⟨h,w|w|⟨a,b,c⟩⟩
  · obtain ⟨k,kx⟩ := u
    exact ⟨k,kx,h,Or.inl w⟩
  · exact ⟨i,w,h,Or.inr (Or.inl rfl)⟩
  exact ⟨j,b,h,Or.inr (Or.inr ⟨a,rfl,c⟩)⟩

def correction (x : Finset ℕ) : Finset Cell :=
  if 0 ∈ x then (if 1 ∈ x then ∅ else {(1,0)}) else
    (if 1 ∈ x then {(0,1)} else ∅)

theorem correction_size : (correction x).card=apart x := by
  unfold correction apart
  split_ifs <;> simp

theorem correction_mem {i j : ℕ} :
    (i,j) ∈ correction x ↔
      ((i=0 ∧ j=1) ∨ (i=1 ∧ j=0)) ∧ i ∉ x ∧ j ∈ x := by
  constructor
  · unfold correction
    split_ifs <;> simp
    all_goals rintro rfl rfl; simp_all
  rintro ⟨(⟨rfl,rfl⟩|⟨rfl,rfl⟩),a,b⟩ <;> simp [correction,a,b]

theorem complement (a : 2≤m) (b : m≤n) (u : x.Nonempty) :
    grid m n e \ x.biUnion (vote m n e) = miss m n x ∪ correction x := by
  ext ⟨i,j⟩
  rw [mem_sdiff,seen u,mem_union,correction_mem]
  simp only [miss,grid,mem_union,mem_product,mem_range,mem_sdiff,mem_Ico,mem_singleton]
  by_cases ij : (i=0 ∧ j=1) ∨ (i=1 ∧ j=0)
  · rcases ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp [show 0<m by omega,show 1<m by omega,show ¬ m≤0 by omega,
        show ¬ m≤1 by omega,show ¬ n≤0 by omega,show ¬ n≤1 by omega] <;> tauto
  by_cases l : i<m
  · simp [l,ij,show ¬m≤i by omega,
      show ¬n≤i by omega]
    tauto
  simp only [l,ij]
  by_cases r : i<n
  · simp [show m≤i by omega, show i<n+e by omega, show ¬n≤i by omega,r]
    tauto
  simp [show n≤i by omega,r]
  tauto

theorem score_size (a : 2≤m) (b : m≤n) (u : x.Nonempty) :
    score (vote m n e) x +
    ((range m \ x).card*(range m \ x).card+(Ico m n \ x).card) + apart x
      = m*m+(n-m)+e := by
  have sub : x.biUnion (vote m n e) ⊆ grid m n e :=
    biUnion_subset.mpr (fun _ _ => filter_subset _ _)
  have le := card_le_card sub
  have d : Disjoint (miss m n x) (correction x) := by
    rw [disjoint_left]
    rintro ⟨i,j⟩ h z
    obtain ⟨q,_,r⟩ := correction_mem.mp z
    simp only [miss,mem_union,mem_product,mem_sdiff,mem_Ico,mem_range,r,not_true_eq_false,and_false,false_and, false_or] at h
    omega
  have q := congrArg card (complement (e:=e) a b u)
  rw [card_sdiff sub, card_union_of_disjoint d,miss_size,correction_size] at q
  rw [grid_size b] at q le
  unfold score
  omega

end Box
end Timing
