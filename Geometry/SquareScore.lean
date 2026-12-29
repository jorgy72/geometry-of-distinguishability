import Geometry.SquareCore
/-! A closed form for the best count on the square with a singleton tail. -/
open Finset
namespace Timing
namespace Box

def target (m n e k : ℕ) : ℕ :=
  if k=0 then 0 else m*m+(n-m)+e - ((m-k)*(m-k)+(n-max m k))

variable {m n e k : ℕ} {x : Finset ℕ}

theorem missing (b : m≤n) (s : x ⊆ range n) :
    (range m \ x).card + (Ico m n \ x).card = n - x.card := by
  have u : range n \ x = (range m \ x) ∪ (Ico m n \ x) := by
    ext i; by_cases w : i ∈ x <;> simp [w]
    omega
  have d : Disjoint (range m \ x) (Ico m n \ x) := by
    rw [disjoint_left]
    intro i h w
    simp only [mem_range,mem_Ico,mem_sdiff] at h w
    omega
  have v := congrArg card u
  rwa [card_sdiff s,card_range,card_union_of_disjoint d,eq_comm] at v

theorem monotone_square {a b : ℕ} (h : a ≤ b) :
    a*a + b ≤ b*b + a := by
  rcases h.eq_or_lt with v|v
  · subst b; exact le_rfl
  have u := Nat.mul_le_mul v h
  nlinarith only [u,Nat.mul_le_mul_left a h,Nat.mul_le_mul_left b v, Nat.zero_le a]

theorem cost (a : 2 ≤ m) (b : m ≤ n) (s : x ⊆ range n) :
    score (vote m n e) x + apart x ≤ target m n e x.card := by
  by_cases z : x=∅
  · simp [z,score,apart,target]
  have u := nonempty_iff_ne_empty.mpr z
  have l := score_size (e:=e) a b u
  have r := missing b s
  have v : x.card ≤ n := by simpa using card_le_card s
  have p : m - x.card ≤ (range m \ x).card := by
    have h := card_inter_add_card_sdiff (range m) x
    rw [card_range] at h
    have k := card_le_card (inter_subset_right (s₁:=range m) (s₂:=x))
    omega
  have t := monotone_square p
  rw [target,if_neg (card_ne_zero.mpr u)]
  omega

theorem exact_cost (a : 2 ≤ m) (b : m ≤ n) (s : x ⊆ range n)
    (shape : x ⊆ range m ∨ range m ⊆ x) :
    score (vote m n e) x + apart x = target m n e x.card := by
  by_cases z : x=∅
  · simp [z,score,apart,target]
  have u := nonempty_iff_ne_empty.mpr z
  have l := score_size (e:=e) a b u
  have r := missing b s
  have v : x.card ≤ n := by simpa using card_le_card s
  have p : (range m \ x).card = m - x.card := by
    rcases shape with h|h
    · rw [card_sdiff h,card_range]
    have z : range m \ x = ∅ := by
      ext i; simp; exact fun v => h (mem_range.mpr v)
    have w : m ≤ x.card := by simpa using card_le_card h
    rw [z,card_empty]
    omega
  rw [target,if_neg (card_ne_zero.mpr u)]
  rw [p] at l r
  omega

theorem target_end (a : 2 ≤ m) (b : m ≤ n) :
    target m n e n = (grid m n e).card := by
  rw [target,if_neg (by omega), Nat.sub_eq_zero_of_le b, max_eq_right b, grid_size b]
  simp

theorem target_before (a : 2 ≤ m) (b : m ≤ n) (h : k<n) :
    target m n e k < (grid m n e).card := by
  rw [target,grid_size b]
  have u : 0 < m*m := Nat.mul_pos (by omega) (by omega)
  by_cases v : k<m
  · have w : 0 < (m-k)*(m-k) := Nat.mul_pos (by omega) (by omega)
    split <;> omega
  rw [max_eq_right (by omega : m ≤ k)]
  split <;> omega

end Box
end Timing
