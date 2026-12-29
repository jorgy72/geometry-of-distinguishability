import Geometry.TimingBase
/-! Interpolation between tight sets and its use on a list of checkpoints. -/
open Finset
namespace Timing
variable {P : Type} [DecidableEq P]
variable {f : Finset P → ℕ} {g : ℕ → ℕ} {n : ℕ}

theorem Curve.gain (F : Curve f g n) {i j : ℕ} (h : i ≤ j) (e : j ≤ n) :
    g i + (j-i) ≤ g j := by
  induction j, h using Nat.le_induction with
  | base => simp
  | succ j h ih =>
    have := F.rise j (by omega)
    specialize ih (by omega)
    omega

theorem Curve.next (F : Curve f g n) {i j : ℕ} (h : i < j) (e : j ≤ n)
    {x y : Finset P} (sub : x ⊆ y) (cx : x.card = i) (cy : y.card = j)
    (fx : f x = g i) (fy : f y = g j) (ch : Chord g i j) :
    ∃ u : Finset P, x ⊆ u ∧ u ⊆ y ∧ u.card = i+1 ∧ f u = g (i+1) := by
  have inc := F.rise i (by omega)
  let d := g (i+1) - g i - 1
  have pos : g i + d < g (i+1) := by dsimp [d]; omega
  have left := ch (i+1) (by omega) h d
  rw [show i+1-i = 1 by omega, one_mul] at left
  have cross := left.resolve_left (not_le.mpr pos)
  by_contra bad
  have cap : f y ≤ f x + (y.card-x.card)*d := by
    apply F.sub sub
    intro a ay ax
    have w : (insert a x).card=i+1 := by rw [card_insert_of_not_mem ax,cx]
    have r := F.cap (insert a x) (by omega)
    rw [w] at r
    have ne : f (insert a x) ≠ g (i+1) :=
      fun z => bad ⟨_,subset_insert _ _,insert_subset ay sub,w,z⟩
    dsimp [d]
    omega
  rw [cx,cy,fx,fy,show j-i=(j-(i+1))+1 by omega, Nat.add_mul,one_mul] at cap
  omega

theorem Curve.later (F : Curve f g n) {i j : ℕ} (h : i < j) (e : j ≤ n)
    {x y : Finset P} (sub : x ⊆ y) (cx : x.card = i) (cy : y.card = j)
    (fx : f x = g i) (fy : f y = g j) (ch : Chord g i j) :
    Chord g (i+1) j := by
  let d := g (i+1) - g i
  have inc := F.rise i (by omega)
  have ed : g (i+1) = g i + d := by dsimp [d]; omega
  have cap : f y ≤ f x + (y.card-x.card)*d := by
    apply F.sub sub
    intro a _ ax
    have w : (insert a x).card=i+1 := by rw [card_insert_of_not_mem ax,cx]
    have r := F.cap (insert a x) (by omega)
    rwa [w,ed,←fx] at r
  rw [cx,cy,fx,fy] at cap
  intro k ik kj t
  by_cases small : t ≤ d
  · obtain a|a := ch k (by omega) kj t
    · left
      rw [show k-i=(k-(i+1))+1 by omega,Nat.add_mul,one_mul] at a
      omega
    exact Or.inr a
  left
  have q : g k ≤ g i + (k-i)*d := by
    obtain a|a := ch k (by omega) kj d
    · exact a
    rw [show j-i=(k-i)+(j-k) by omega, Nat.add_mul] at cap
    omega
  rw [show k-i=(k-(i+1))+1 by omega,Nat.add_mul,one_mul] at q
  have := Nat.mul_le_mul_left (k-(i+1)) (le_of_not_ge small)
  omega

theorem Curve.bridge (F : Curve f g n) {i j : ℕ} (h : i ≤ j) (e : j ≤ n)
    {x y : Finset P} (sub : x ⊆ y) (cx : x.card = i) (cy : y.card = j)
    (fx : f x = g i) (fy : f y = g j) (ch : Chord g i j) :
    Path f g i j x y := by
  induction h using Nat.decreasingInduction generalizing x with
  | self =>
    have z := eq_of_subset_of_card_le sub (by omega)
    subst y
    exact Path.point cx fx
  | of_succ i h ih =>
    obtain ⟨u,xu,uy,cu,fu⟩ := F.next h e sub cx cy fx fy ch
    have p := F.later h e sub cx cy fx fy ch
    exact (Path.edge cx cu fx fu xu).merge (ih uy cu fu p) (by omega) h

/-- Only tightness and compatibility at the specified points is required. -/
def At (n : ℕ) (B : Finset ℕ) (k : ℕ) := k=0 ∨ k=n ∨ k ∈ B

def Possible (f : Finset P → ℕ) (g : ℕ → ℕ) (n : ℕ) (B : Finset ℕ) : Prop :=
  ∃ a : ℕ → Finset P,
    (∀ i ≤ n, At n B i → (a i).card=i ∧ f (a i) = g i) ∧
    ∀ i j, i ≤ j → j ≤ n → At n B i → At n B j → a i ⊆ a j

def Perfect (f : Finset P → ℕ) (g : ℕ → ℕ) (n : ℕ) : Prop :=
  ∃ y, Path f g 0 n ∅ y

theorem Curve.splice (F : Curve f g n) (B : Finset ℕ)
    (good : ∀ i j, i < j → j ≤ n → At n B i → At n B j →
      (∀ k, i < k → k < j → k ∉ B) → Chord g i j)
    (can : Possible f g n B) : Perfect f g n := by
  classical
  obtain ⟨a,t,m⟩ := can
  have all : ∀ j ≤ n, At n B j → Path f g 0 j (a 0) (a j) := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro jn aj
      by_cases e : j=0
      · subst j
        exact Path.point (t 0 jn aj).1 (t 0 jn aj).2
      let X := (range j).filter (At n B)
      have mx : X.Nonempty := ⟨0,mem_filter.mpr
        ⟨mem_range.mpr (by omega),Or.inl rfl⟩⟩
      let i := X.max' mx
      obtain ⟨lt,ai⟩ := mem_filter.mp (show i ∈ X from max'_mem X mx)
      have ij := mem_range.mp lt
      have gap : ∀ k, i < k → k < j → k ∉ B := by
        intro k ik kj inp
        have := le_max' X k (mem_filter.mpr
          ⟨mem_range.mpr kj,Or.inr (Or.inr inp)⟩)
        exact (not_le.mpr ik) this
      have ti := t i (by omega) ai
      have tj := t j jn aj
      have u := F.bridge ij.le jn (m i j ij.le jn ai aj)
        ti.1 tj.1 ti.2 tj.2 (good i j ij jn ai aj gap)
      exact (ih i ij (by omega) ai).merge u (Nat.zero_le _) ij.le
  have z : a 0 = ∅ := card_eq_zero.mp (t 0 (Nat.zero_le _) (Or.inl rfl)).1
  have h := all n le_rfl (Or.inr (Or.inl rfl))
  rw [z] at h
  exact ⟨a n,h⟩

end Timing
