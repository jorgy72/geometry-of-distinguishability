import Geometry.Breaks
import Geometry.LowExcess
/-! The quadratic certificate for an obstruction to perfect ordering. -/
namespace Timing
open Finset
variable {P : Type} [DecidableEq P] {f : Finset P → ℕ} {g : ℕ → ℕ} {n : ℕ}

/-- Only internal indices cost a checkpoint. -/
def inside (n : ℕ) (B : Finset ℕ) := B.filter (fun k => 0<k ∧ k<n)

theorem insideAt {B : Finset ℕ} {k : ℕ} (h : k ∈ B) (b : k ≤ n) :
    At n (inside n B) k := by
  by_cases t : k=0
  · exact Or.inl t
  by_cases u : k=n
  · exact Or.inr (Or.inl u)
  exact Or.inr (Or.inr (mem_filter.mpr ⟨h,by omega⟩))

def Plan (f : Finset P → ℕ) (g : ℕ → ℕ) (n : ℕ) (B : Finset ℕ) :=
    (∀ k ∈ B, 0 < k ∧ k < n) ∧ n + B.card*(B.card+1) ≤ g n ∧
    (Possible f g n B → Perfect f g n)

theorem Curve.plan (F : Curve f g n) (pos : 0<n) (size : n+2 ≤ g n) :
    ∃ B, Plan f g n B := by
  by_cases small : g n ≤ n+5
  · obtain ⟨i,b,m,l⟩ := support g n
    have c : (inside n {i}).card ≤ 1 :=
      (card_filter_le _ _).trans (by simp)
    refine ⟨inside n {i},fun _ h => (mem_filter.mp h).2,?_,
      F.one small b m l (insideAt (mem_singleton_self i) b)⟩
    nlinarith only [c,size,Nat.mul_le_mul c (Nat.add_le_add_right c 1)]
  by_cases D : Decr g n
  · refine ⟨breaks g n,?_,?_, F.splice _ (fun _ _ ij jn _ _ gap =>
      D.chord F.rise ij jn gap)⟩
    · intro k h
      obtain ⟨c,t⟩ := mem_filter.mp h
      exact ⟨t.1,mem_range.mp c⟩
    have q := breaks_bound g F.rise D pos
    dsimp only at q
    omega
  unfold Decr at D
  push_neg at D
  obtain ⟨j,u,v,w⟩ := D
  let B := inside n {j-1,j+1}
  have c : B.card ≤ 2 :=
    (card_filter_le _ _).trans (le_trans (card_insert_le _ _) (by simp))
  refine ⟨B,fun _ h => (mem_filter.mp h).2,?_,?_⟩
  · have := Nat.mul_le_mul c (Nat.add_le_add_right c 1)
    omega
  intro can
  exact False.elim ((not_le.mpr w) (F.down u v (insideAt (by simp) (by omega))
    (insideAt (by simp) v) can))

/-- Any order that reaches the final optimum and has all target cardinalities
is a witness of compatibility if it meets all listed targets. -/
def Order (f : Finset P → ℕ) (g : ℕ → ℕ) (n : ℕ) (a : ℕ → Finset P) :=
    (∀ i ≤ n, (a i).card = i) ∧
    (∀ i j, i ≤ j → j ≤ n → a i ⊆ a j) ∧ f (a n) = g n

theorem Curve.unavoidable (F : Curve f g n) (pos : 0<n) (size : n+2 ≤ g n)
    (bad : ¬ Perfect f g n) :
    ∃ B : Finset ℕ, (∀ k ∈ B, 0<k ∧ k<n) ∧ n+B.card*(B.card+1) ≤ g n ∧
      ∀ a, Order f g n a → ∃ k ∈ B, f (a k) < g k := by
  obtain ⟨B,p,q,r⟩ := F.plan pos size
  refine ⟨B,p,q,?_⟩
  intro a ord
  by_contra none
  apply bad
  apply r
  refine ⟨a,?_,fun i j ij jn _ _ => ord.2.1 i j ij jn⟩
  intro k kn h
  have c := ord.1 k kn
  have bound := F.cap (a k) (by omega)
  rw [c] at bound
  refine ⟨c,?_⟩
  rcases h with h|h|h
  · subst k
    rw [F.zero] at bound ⊢
    omega
  · subst k; exact ord.2.2
  exact Nat.le_antisymm bound (le_of_not_gt (fun t => none ⟨k,h,t⟩))

end Timing
