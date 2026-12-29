import Geometry.Triple
/-! End of the matching construction. The bound is attained at every
horizon and every feasible sample size. The target may be reached at
all lower values of A by adding cases detected by every test. -/
namespace Timing
open Finset

namespace Triple
variable {n e k : ℕ}

theorem complete (p : 3 ≤ n) : target e n = (cases n e).card := by
  rw [size,target,min_eq_right p,if_neg (by omega),if_neg (by omega),Nat.add_zero]

theorem table (p : 3 ≤ n) : Table (actual n e) (cases n e) (target e) n := by
  refine ⟨?_,?_,valid,complete p,?_⟩
  · intro x _
    unfold actual
    rw [val_score,← val_card x]
    exact cap
  · intro i h
    by_cases q : i=1
    · subst i
      let a : Fin (n+1) := ⟨n,by omega⟩
      refine ⟨{a},card_singleton _,?_⟩
      simp [score,actual,vote,a,total,target,
        show ({n} ∩ range n : Finset ℕ) = ∅ by ext k; simp]
      omega
    have d := choice (e:=e) h
    exact ⟨_,d.1,by simpa [q] using d.2⟩
  intro k h
  rw [target,size]
  split_ifs <;> omega

theorem failure (p : 3 ≤ n) :
    ¬ Perfect (score (actual n e)) (target e) n := by
  rintro ⟨_,w,_,_,h,m⟩
  let z (k : ℕ) := valSet (w k)
  have c : ∀ k≤n, (z k).card=k := fun k kn =>
    (val_card _).trans (h k (Nat.zero_le _) kn).1
  have u : ∀ k, 1≤k → k≤n → score (vote n e) (z k) =
      target e k ∧ (z k).Nonempty := by
    intro k a b
    refine ⟨?_,card_pos.mp (by rw [c k b]; exact a)⟩
    have v := (h k (Nat.zero_le _) b).2
    unfold actual at v
    rw [val_score] at v
    exact v
  have outside : n ∉ z n := by
    intro t
    have d : (z n ∩ range n).card < (z n).card := by
      apply card_lt_card
      refine ⟨inter_subset_left,fun s => ?_⟩
      have := (mem_inter.mp (s t)).2
      simp at this
    rw [c _ le_rfl] at d
    obtain ⟨b,v⟩ := u n (by omega) le_rfl
    rw [count v,if_pos t,complete p,size] at b
    omega
  have sub : z 1 ⊆ z n :=
    map_subset_map.mpr (m 1 n (by omega) (by omega) le_rfl)
  obtain ⟨b,v⟩ := u 1 le_rfl (by omega)
  rw [count v,if_neg (fun t => outside (sub t)),target] at b
  have g : (z 1 ∩ range n).card ≤ (z 1).card := card_le_card inter_subset_left
  have a : (z 1 ∩ range 3).card ≤ (z 1).card := card_le_card inter_subset_left
  rw [c 1 (by omega)] at a g
  simp at b
  omega

theorem one_sharp (p : 3≤n) : Sharp (actual n e) (cases n e) (target e) n 1 := by
  refine ⟨table p,failure p,?_⟩
  intro k hk k1
  have q : k=1 := by omega
  subst k
  refine ⟨chosen n,⟨fun _ h => (choice (e:=e) h).1,?_,?_⟩,
    fun _ h => (choice h).2⟩
  · intro i j ij jn
    apply (map_subset_map (f:=Fin.valEmbedding)).mp
    change valSet (limit _ _) ⊆ valSet (limit _ _)
    rw [val_limit (range_subset.mpr (by omega)),val_limit (range_subset.mpr (by omega))]
    exact range_subset.mpr ij
  have h := (choice (e:=e) (n:=n) le_rfl).2
  simpa [show n≠1 by omega] using h

end Triple

theorem attain {n N A : ℕ} (h : 3≤n) (g : n+3≤N) (p : 0<A) (a : A<n)
    (s : n+A*(A+1)≤N) :
    ∃ (L : ℕ) (S : Fin L → Finset Box.Cell) (W : Finset Box.Cell) (b : ℕ → ℕ),
      W.card = N ∧ Sharp S W b n A := by
  by_cases one : A=1
  · subst A
    let e := N-n-3
    refine ⟨n+1,Triple.actual n e,Triple.cases n e,Triple.target e,?_,
      Triple.one_sharp h⟩
    rw [Triple.size]
    dsimp [e]
    omega
  let e := N - (n+A*(A+1))
  refine ⟨n,Box.actual (A+1) n e,Box.grid (A+1) n e,
    Box.target (A+1) n e,?_,?_⟩
  · rw [Box.grid_size a]
    dsimp [e]
    have u : (A+1)*(A+1)=A*(A+1)+A+1 := by ring
    omega
  simpa using (Box.square_sharp (e:=e) (m:=A+1) (n:=n) (by omega) (by omega))

#print axioms Timing.attain
end Timing
