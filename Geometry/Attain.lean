import Geometry.Posting
/-! Sharp tables with at least two loss positions. -/
open Finset
namespace Timing

/-- A matching obstruction and all of the single-loss orders. -/
structure Sharp {P C : Type} [DecidableEq P] [DecidableEq C]
    (S : P → Finset C) (W : Finset C) (g : ℕ → ℕ) (n A : ℕ) : Prop where
  data : Table S W g n
  failure : ¬ Perfect (score S) g n
  single : ∀ k, 1≤k → k≤A → ∃ a, Order (score S) g n a ∧
    ∀ i≤n, score S (a i) + (if i=k then 1 else 0) = g i

theorem Sharp.necessary {P C : Type} [DecidableEq P] [DecidableEq C]
    {S : P → Finset C} {W : Finset C} {g : ℕ → ℕ} {n A : ℕ}
    (U : Sharp S W g n A) {B : Finset ℕ} (bn : ∀ k ∈ B, k<n)
    (hit : ∀ a, Order (score S) g n a → ∃ k ∈ B, score S (a k) < g k) :
    A ≤ B.card := by
  have s : Ico 1 (A+1) ⊆ B := by
    intro i hi
    obtain ⟨pi,ia⟩ := mem_Ico.mp hi
    obtain ⟨a,o,h⟩ := U.single i pi (by omega)
    obtain ⟨k,u,l⟩ := hit a o
    have := h k (bn k u).le
    by_cases v : k=i
    · exact v ▸ u
    simp [v] at this
    omega
  have t := card_le_card s
  rw [Nat.card_Ico] at t
  omega

namespace Box
variable {m n e : ℕ}

theorem grid_table (a : 3≤m) (b : m≤n) :
    Table (actual m n e) (grid m n e) (target m n e) n := by
  refine ⟨?_,?_,fun _ => filter_subset _ _,target_end (by omega) b,
    fun _ h => target_before (by omega) b h⟩
  · intro x _
    unfold actual
    rw [val_score]
    have h := cost (e:=e) (by omega : 2≤m) b (val_sub x)
    rw [val_card] at h
    omega
  intro k kn
  obtain ⟨r,p,q,s⟩ : ∃ r : ℕ, 1≤r ∧ r<m ∧ k≠r := by
    by_cases z : k=1
    · exact ⟨2,by omega,by omega,by omega⟩
    exact ⟨1,by omega,by omega,z⟩
  have h := stage_law (e:=e) p q b kn
  exact ⟨stage n r k,h.1,by simpa [s] using h.2⟩

theorem no_perfect (a : 3≤m) (b : m≤n) :
    ¬ Perfect (score (actual m n e)) (target m n e) n := by
  rintro ⟨y,w,_,_,h,p⟩
  let z (k : ℕ) := valSet (w k)
  have c : ∀ k≤n, (z k).card=k := fun k kn =>
    (val_card _).trans (h k (Nat.zero_le _) kn).1
  have t : ∀ k≤n, apart (z k) = 0 := by
    intro k kn
    have u := cost (e:=e) (by omega : 2≤m) b (val_sub (w k))
    have v := (h k (Nat.zero_le _) kn).2
    unfold actual at v
    rw [val_score] at v
    rw [val_card,(h k (Nat.zero_le _) kn).1,v] at u
    dsimp [z]
    omega
  have none : ∀ k≤n, 0 ∉ z k ∧ 1 ∉ z k := by
    intro k
    induction k with
    | zero =>
      intro kn
      have emp := card_eq_zero.mp (c 0 kn)
      simp [emp]
    | succ k ih =>
      intro kn
      specialize ih (by omega)
      have v := t (k+1) kn
      have s : z k ⊆ z (k+1) := map_subset_map.mpr
        (p k (k+1) (Nat.zero_le _) (by omega) kn)
      have q : ¬ (0 ∈ z (k+1) ∧ 1 ∈ z (k+1)) := by
        rintro ⟨l,r⟩
        have sub : insert 0 (insert 1 (z k)) ⊆ z (k+1) :=
          insert_subset l (insert_subset r s)
        have u := card_le_card sub
        rw [card_insert_of_not_mem (by simp [ih.1]),card_insert_of_not_mem ih.2,
          c k (by omega),c (k+1) kn] at u
        omega
      unfold apart at v
      split_ifs at v <;> first | omega | tauto
  have eu := eq_of_subset_of_card_le (val_sub (w n))
    (by rw [card_range]; exact (c n le_rfl).symm.le)
  have bad := (none n le_rfl).1
  change 0 ∉ valSet (w n) at bad
  rw [eu,mem_range] at bad
  omega

theorem square_sharp (a : 3≤m) (b : m≤n) :
    Sharp (actual m n e) (grid m n e) (target m n e) n (m-1) := by
  refine ⟨grid_table a b,no_perfect a b,?_⟩
  intro k hk km
  exact ⟨stage n k,stage_order hk (by omega) b,
    fun _ h => (stage_law hk (by omega) b h).2⟩

end Box
end Timing
