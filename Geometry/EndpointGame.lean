import Geometry.Expose
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
/-! From an unavoidable budget list to the randomized minimax value.
The distribution is any finite mixture with real probabilities. -/
namespace Timing
open Finset
noncomputable section

def loss {P : Type} (f : Finset P → ℕ) (g : ℕ → ℕ)
    (a : ℕ → Finset P) (k : ℕ) : ℕ := g k - f (a k)

variable {P C I : Type} [DecidableEq P] [DecidableEq C]
variable {S : P → Finset C} {W : Finset C} {g : ℕ → ℕ} {n A : ℕ}

/-- Every mixture pays at least 1/A at some intermediate stage. -/
theorem Table.mixed [Fintype I] (D : Table S W g n) (hn : 0<n)
    (bad : ¬ Perfect (score S) g n)
    (maximum : ∀ b : ℕ, b<n → n+b*(b+1)≤W.card → b≤A)
    (a : I → ℕ → Finset P) (valid : ∀ j, Order (score S) g n (a j))
    (p : I → ℝ) (nonneg : ∀ j, 0≤p j) (total : ∑ j, p j=1) :
    ∃ k : ℕ, 0<k ∧ k<n ∧ 1 ≤ (A:ℝ) * ∑ j, p j * loss (score S) g (a j) k := by
  classical
  obtain ⟨_,B,rangeB,cost,hit⟩ := D.checkpoints hn bad
  have sub : B ⊆ Ico 1 n := fun k h => mem_Ico.mpr (rangeB k h)
  have t := card_le_card sub
  rw [Nat.card_Ico] at t
  have size := maximum _ (by omega) cost
  let u (k : ℕ) := ∑ j, p j * loss (score S) g (a j) k
  have positive (j : I) (k : ℕ) :
      0 ≤ p j * loss (score S) g (a j) k :=
    mul_nonneg (nonneg j) (Nat.cast_nonneg _)
  have lower : (1:ℝ) ≤ ∑ k ∈ B, u k := by
    dsimp only [u]
    rw [sum_comm,← total]
    apply sum_le_sum
    intro j _
    obtain ⟨k,mem,strict⟩ := hit _ (valid j)
    have c : (1:ℝ) ≤ loss (score S) g (a j) k := by
      exact_mod_cast (show 1 ≤ loss (score S) g (a j) k by unfold loss; omega)
    apply le_trans _ (single_le_sum (f:=fun v => p j * loss (score S) g (a j) v)
      (fun i _ => positive j i) mem)
    exact le_mul_of_one_le_right (nonneg j) c
  have haveB : B.Nonempty := by
    by_contra e
    simp [not_nonempty_iff_eq_empty.mp e] at lower
    linarith
  obtain ⟨k,hk,greatest⟩ := exists_max_image B u haveB
  have r := sum_le_sum greatest
  rw [sum_const,nsmul_eq_mul] at r
  have cmp : (B.card:ℝ) ≤ A := by exact_mod_cast size
  have v : 0 ≤ u k := sum_nonneg (fun j _ => positive j k)
  exact ⟨k,(rangeB k hk).1,(rangeB k hk).2,lower.trans
    (r.trans (mul_le_mul_of_nonneg_right cmp v))⟩

theorem Sharp.uniform (D : Sharp S W g n A) :
    ∃ a : Fin A → ℕ → Finset P, (∀ j, Order (score S) g n (a j)) ∧
      ∀ k ≤ n, (∑ j, loss (score S) g (a j) k) ≤ 1 := by
  classical
  have w (j : Fin A) := D.single (j.val+1) (by omega) j.isLt
  let a := fun j : Fin A => Classical.choose (w j)
  have h (j : Fin A) := Classical.choose_spec (w j)
  refine ⟨a,fun j => (h j).1,?_⟩
  intro k kn
  have e (j : Fin A) :
      loss (score S) g (a j) k = if k=j.val+1 then 1 else 0 := by
    have t := (h j).2 k kn
    change score S (a j k) + _ = _ at t
    unfold loss
    omega
  by_cases t : ∃ j : Fin A, k=j.val+1
  · obtain ⟨j,z⟩ := t
    rw [sum_eq_single j]
    · rw [e,if_pos z]
    · intro b _ ne
      rw [e,if_neg (by intro w; apply ne; exact Fin.ext (by omega))]
    simp
  have r : ∀ j : Fin A, loss (score S) g (a j) k = 0 := by
    intro j; rw [e,if_neg (fun u => t ⟨j,u⟩)]
  simp [r]

#print axioms Timing.Table.mixed
#print axioms Timing.Sharp.uniform
end
end Timing
