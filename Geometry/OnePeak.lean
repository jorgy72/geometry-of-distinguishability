import Geometry.EndpointGame
/-! Equality in the scenario bound forces an order with no loss off
each prescribed stage. The proof uses a strict weighted separation. -/
namespace Timing
open Finset
noncomputable section

def Barrier {P : Type} (f : Finset P → ℕ) (g : ℕ → ℕ) (n d : ℕ) :=
  ∀ a, Order f g n a → ∃ i, 0<i ∧ i<n ∧ d ≤ loss f g a i

def Single {P : Type} (f : Finset P → ℕ) (g : ℕ → ℕ) (n t : ℕ) :=
  ∃ a, Order f g n a ∧ ∀ i, 0<i → i<n → i≠t → loss f g a i = 0

variable {P I : Type} [Fintype I] {f : Finset P → ℕ} {g : ℕ → ℕ}
variable {n d t : ℕ}

theorem Barrier.single (D : Barrier f g n d) (pos : 0<d)
    (a : I → ℕ → Finset P) (valid : ∀ j, Order f g n (a j))
    (p : I → ℝ) (nonneg : ∀ j, 0≤p j) (total : ∑ j, p j=1)
    (M : ℝ) (cap : ∀ k, 0 < k → k < n →
      ∑ j, p j * loss f g (a j) k ≤ M)
    (limit : ((n-1:ℕ):ℝ)*M ≤ d) (lo : 0<t) (hi : t<n) :
    Single f g n t := by
  classical
  by_contra miss
  let B := (Ico 1 n).erase t
  have whole : t ∈ Ico 1 n := mem_Ico.mpr ⟨lo,hi⟩
  have size : ((n-1:ℕ):ℝ) = B.card + (1:ℝ) := by
    have h : n-1 = B.card+1 := by
      rw [show B = (Ico 1 n).erase t by rfl,card_erase_of_mem whole,Nat.card_Ico]
      omega
    exact_mod_cast h
  let v (j : I) (k : ℕ) : ℝ := loss f g (a j) k
  have nn (j : I) (k : ℕ) : 0 ≤ v j k := Nat.cast_nonneg _
  have lower (j : I) :
      (d:ℝ)*d ≤ (d:ℝ) * (∑ k ∈ B, v j k) + ((d:ℝ)-1)*v j t := by
    have ex (k : ℕ) (h : k ∈ B) : v j k ≤ ∑ k ∈ B, v j k :=
      single_le_sum (fun i _ => nn j i) h
    have pd : (1:ℝ) ≤ d := by exact_mod_cast (show 1≤d by omega)
    obtain ⟨k,kp,kn,maj⟩ := D _ (valid j)
    have w : (d:ℝ) ≤ v j k := by dsimp [v]; exact_mod_cast maj
    by_cases e : k=t
    · subst k
      have ext : ∃ i, 0<i ∧ i<n ∧ i≠t ∧ loss f g (a j) i ≠ 0 := by
        by_contra none
        apply miss
        exact ⟨a j,valid j,fun i ip ib it => by
          by_contra z
          exact none ⟨i,ip,ib,it,z⟩⟩
      obtain ⟨i,ip,ib,it,z⟩ := ext
      have t1 : (1:ℝ) ≤ v j i := by
        dsimp [v]
        exact_mod_cast (show 1≤loss f g (a j) i by omega)
      have b := t1.trans (ex i (mem_erase.mpr ⟨it,mem_Ico.mpr ⟨ip,ib⟩⟩))
      nlinarith only [mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α:=ℝ) d),
        mul_le_mul_of_nonneg_left w (sub_nonneg.mpr pd)]
    have b := w.trans (ex k (mem_erase.mpr ⟨e,mem_Ico.mpr ⟨kp,kn⟩⟩))
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg _))
      (mul_nonneg (sub_nonneg.mpr pd) (nn j t))
  have bd : (d:ℝ)*d ≤ (d:ℝ) * (∑ k ∈ B, ∑ j, p j * v j k) +
       ((d:ℝ)-1)*(∑ j, p j * v j t) := by
    calc
      (d:ℝ)*d = ∑ j, p j * ((d:ℝ)*d) := by rw [← sum_mul,total,one_mul]
      _ ≤ ∑ j, p j * ((d:ℝ)*(∑ k ∈ B, v j k) + ((d:ℝ)-1)*v j t) :=
        sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (lower j) (nonneg j))
      _ = _ := by
        rw [sum_comm (s:=B)]
        simp only [mul_add,mul_sum,sum_add_distrib]
        congr 1 <;> apply sum_congr rfl <;> intro j _
        · apply sum_congr rfl
          intros
          ring
        ring
  have up : (∑ k ∈ B, ∑ j, p j * v j k) ≤ (B.card:ℝ)*M := by
    have u := sum_le_sum (s:=B) (fun k hk => cap k
      (mem_Ico.mp (mem_erase.mp hk).2).1 (mem_Ico.mp (mem_erase.mp hk).2).2)
    rwa [sum_const,nsmul_eq_mul] at u
  have r : ∑ j, p j * v j t ≤ M := cap t lo hi
  have pd : (1:ℝ) ≤ d := by exact_mod_cast (show 1≤d by omega)
  have pm : 0<M := by
    have u : 0 ≤ ∑ j, p j * v j t :=
      sum_nonneg (fun j _ => mul_nonneg (nonneg j) (nn j t))
    by_contra a0
    have z : M=0 := by linarith
    rw [z,mul_zero] at up
    rw [z] at r
    nlinarith only [bd,pd,mul_le_mul_of_nonneg_left up (Nat.cast_nonneg (α:=ℝ) d),
      mul_le_mul_of_nonneg_left r (sub_nonneg.mpr pd)]
  rw [size] at limit
  nlinarith only [bd,pm,mul_le_mul_of_nonneg_left up (Nat.cast_nonneg (α:=ℝ) d),
    mul_le_mul_of_nonneg_left r (sub_nonneg.mpr pd),
    mul_le_mul_of_nonneg_left limit (Nat.cast_nonneg (α:=ℝ) d)]

end
end Timing
