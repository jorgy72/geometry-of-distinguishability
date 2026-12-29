import Geometry.SumGap
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat

/-!
Endpoint convention: label j+1 must occur in every representation of each
sum a(j+1),...,b(j+1). f(0)=0 is a neutral padding symbol.
The width r(j+1) counts consecutive target sums, including both ends.
-/
namespace SumDial
open Finset

structure Scheme (k n : ℕ) (r f a b : ℕ → ℕ) : Prop where
  arity : 2 ≤ k
  nil : f 0 = 0
  base : b 0 = 0
  sorted : ∀ j < n, b j < a (j+1)
  pos : ∀ j < n, a (j+1) ≤ b (j+1)
  width : ∀ j < n, b (j+1) + 1 - a (j+1) = r (j+1)
  hits : ∀ j < n, ∀ t, a (j+1) ≤ t → t ≤ b (j+1) → Forces k f (j+1) t

def cap (k : ℕ) (r : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => k * cap k r j + r (j+1)

def owned (f : ℕ → ℕ) (m u : ℕ) : Finset ℕ :=
  (Icc 1 u).filter fun x => 1 ≤ f x ∧ f x ≤ m

def fresh (f : ℕ → ℕ) (m v : ℕ) : Finset ℕ :=
  (Icc 1 v).filter fun x => f x = m+1

variable {m n k x u v j : ℕ} {f a b r : ℕ → ℕ}

theorem own : x ∈ owned f m u ↔ (1 ≤ x ∧ x ≤ u) ∧ 1 ≤ f x ∧ f x ≤ m := by
  simp [owned]

theorem newcolor : x ∈ fresh f m v ↔ (1 ≤ x ∧ x ≤ v) ∧ f x = m+1 := by
  simp [fresh]

private theorem scaled (hk : 1 ≤ k) (t : ℕ) : k*t = (k-1)*t+t := by
  rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hk]

theorem Scheme.spaced (w : Scheme k n r f a b) (hj : j < n) :
    (k-1)*b j < a (j+1) := by
  have next := w.sorted _ hj
  cases j with
  | zero => simpa [w.base] using next
  | succ j =>
    have s := w.hits j (by omega) _ (w.pos j (by omega)) le_rfl
    have t := w.hits (j+1) hj _ le_rfl (w.pos _ hj)
    exact s.spacing w.arity t (by omega)
      (lt_of_lt_of_le (Nat.zero_lt_of_lt (w.sorted j (by omega))) (w.pos j (by omega))) next

theorem Scheme.upperColor (w : Scheme k n r f a b) (hj : j ≤ n) : f (b j) = j := by
  cases j with
  | zero => rw [w.base,w.nil]
  | succ j => exact (w.hits _ hj _ (w.pos _ hj) le_rfl).self (by have := w.arity; omega)

theorem combine (h : u ≤ v) :
    (owned f m u).card + (fresh f m v).card ≤ (owned f (m+1) v).card := by
  have dis : Disjoint (owned f m u) (fresh f m v) := by
    rw [disjoint_left]
    intro i e g
    rw [own] at e
    rw [newcolor] at g
    omega
  rw [← card_union_of_disjoint dis]
  apply card_le_card
  intro i hi
  rw [own]
  rcases mem_union.mp hi with e|e
  · rw [own] at e
    omega
  · rw [newcolor] at e
    omega

private theorem codeBound (e : x ∈ (Icc 1 u)) (ht : j < k-1) :
    0 < j*u+x ∧ j*u+x ≤ (k-1)*u := by
  rw [mem_Icc] at e
  have h := Nat.mul_le_mul_right u (show j+1 ≤ k-1 from ht)
  rw [Nat.succ_mul] at h
  omega

private theorem distinctCodes (i j x y u : ℕ) (hx : 1 ≤ x ∧ x ≤ u)
    (hy : 1 ≤ y ∧ y ≤ u) (eq : i*u+x=j*u+y) : i = j ∧ x = y := by
  rcases lt_trichotomy i j with h|h|h
  · have m := Nat.mul_le_mul_right u (show i+1 ≤ j from h)
    rw [Nat.succ_mul] at m
    omega
  · subst j
    omega
  · have m := Nat.mul_le_mul_right u (show j+1 ≤ i from h)
    rw [Nat.succ_mul] at m
    omega

theorem Scheme.reflect (w : Scheme k n r f a b) (hj : j < n) :
    (k-1)*(owned f j (b j)).card ≤
      ((Ico 1 (a (j+1))).filter fun x => f x = j+1).card := by
  let A := owned f j (b j)
  let W := range (k-1) ×ˢ A
  let g := fun p : ℕ × ℕ => a (j+1) - (p.1*b j + p.2)
  have get (p : ℕ × ℕ) (e : p ∈ W) :
      p.1 < k-1 ∧ (1 ≤ p.2 ∧ p.2 ≤ b j) ∧ 1 ≤ f p.2 ∧ f p.2 ≤ j := by
    simpa only [W,A,mem_product,mem_range,own] using e
  have bound (p : ℕ × ℕ) (e : p ∈ W) :
      0 < p.1*b j + p.2 ∧ p.1*b j + p.2 < a (j+1) := by
    have h := get p e
    have z := codeBound (mem_Icc.mpr h.2.1) h.1
    exact ⟨z.1,lt_of_le_of_lt z.2 (w.spaced hj)⟩
  have counts : W.card = (k-1)*(owned f j (b j)).card := by simp [W,A]
  rw [← counts]
  apply card_le_card_of_injOn g
  · intro p hp
    have e := get p hp
    have u := bound p hp
    rw [mem_filter,mem_Ico]
    constructor
    · dsimp [g]
      omega
    apply (w.hits j hj _ le_rfl (w.pos j hj)).residual (g p) (p.2 :: List.replicate p.1 (b j))
    · rw [List.length_cons,List.length_replicate]
      omega
    · rw [List.sum_cons,List.sum_replicate,nmul]
      dsimp [g]
      omega
    · intro x hx
      rcases List.mem_cons.mp hx with eq|mem
      · rw [eq]
        omega
      · rw [(List.mem_replicate.mp mem).2,w.upperColor hj.le]
        omega
  · intro p hp q hq eq
    have h := bound p hp
    have l := bound q hq
    dsimp [g] at eq
    have u := distinctCodes p.1 q.1 p.2 q.2 (b j) (get p hp).2.1 (get q hq).2.1 (by omega)
    exact Prod.ext u.1 u.2

theorem Scheme.more (w : Scheme k n r f a b) (hj : j < n) :
    (k-1)*(owned f j (b j)).card + r (j+1) ≤ (fresh f j (b (j+1))).card := by
  let A := (Ico 1 (a (j+1))).filter fun x => f x = j+1
  let B := Icc (a (j+1)) (b (j+1))
  have width : B.card = r (j+1) := (Nat.card_Icc _ _).trans (w.width _ hj)
  have dis : Disjoint A B := by
    rw [disjoint_left]
    intro i hi e
    exact (not_lt.mpr (mem_Icc.mp e).1) (mem_Ico.mp (mem_filter.mp hi).1).2
  have u : A ∪ B ⊆ fresh f j (b (j+1)) := by
    intro i hi
    rw [newcolor]
    have := w.pos j hj
    rcases mem_union.mp hi with e|e
    · have he := mem_filter.mp e
      have h := mem_Ico.mp he.1
      exact ⟨by omega,he.2⟩
    · have h := mem_Icc.mp e
      have t := w.sorted j hj
      exact ⟨by omega,(w.hits j hj i h.1 h.2).self (by have := w.arity; omega)⟩
  have c := card_le_card u
  rw [card_union_of_disjoint dis,width] at c
  exact le_trans (Nat.add_le_add_right (w.reflect hj) _) c

theorem Scheme.step (w : Scheme k n r f a b) (hj : j < n) :
    k*(owned f j (b j)).card + r (j+1) ≤ (owned f (j+1) (b (j+1))).card := by
  have hk : 1 ≤ k := by have := w.arity; omega
  have tr := combine (m:=j) (f:=f) ((w.sorted j hj).le.trans (w.pos j hj))
  have q := w.more hj
  rw [scaled hk]
  omega

theorem Scheme.lower (w : Scheme k n r f a b) {m : ℕ} (hm : m ≤ n) :
    cap k r m ≤ (owned f m (b m)).card := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    rw [cap]
    exact le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left k (ih (by omega))) _) (w.step hm)

theorem Scheme.bound (w : Scheme k n r f a b) : cap k r n ≤ b n := by
  have u := w.lower (m:=n) le_rfl
  have t := card_le_card (show owned f n (b n) ⊆ Icc 1 (b n) from filter_subset _ _)
  rw [Nat.card_Icc] at t
  omega

end SumDial
