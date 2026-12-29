import Geometry.Changing

/-! The stage index i is zero based. Its minimum is 2*F_(i+3)-3. -/
namespace SumDial
def turn : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | i+2 => turn i + turn (i+1) + 3

structure Walk (n : ℕ) (f c s : ℕ → ℕ) : Prop where
  blank : f 0 = 0
  nonzero : 0 < s 0
  positive : ∀ i ≤ n, 0 < c i
  inc : ∀ i < n, s i < s (i+1)
  change : ∀ i < n, c i ≠ c (i+1)
  forced : ∀ i ≤ n, Forces 2 f (c i) (s i)

variable {n : ℕ} {f c s : ℕ → ℕ}

theorem Walk.step (w : Walk n f c s) (i : ℕ) (hi : i+2 ≤ n) :
    s i + s (i+1) + 3 ≤ s (i+2) :=
  Forces.tripleGap w.blank (w.positive i (by omega)) (w.positive (i+1) (by omega))
      (w.positive (i+2) hi) (w.inc i (by omega)) (w.inc (i+1) (by omega))
      (w.change i (by omega)) (w.change (i+1) (by omega))
      (w.forced i (by omega)) (w.forced (i+1) (by omega)) (w.forced (i+2) hi)

theorem Walk.bound (w : Walk n f c s) (i : ℕ) (hi : i ≤ n) : turn i ≤ s i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    match i with
    | 0 => exact w.nonzero
    | 1 =>
      have p := Forces.pairGap w.blank (w.positive 0 (by omega)) (w.positive 1 hi)
        (w.inc 0 (by omega)) (w.change 0 (by omega)) (w.forced 0 (by omega)) (w.forced 1 hi)
      change s 0 + 2 ≤ s 1 at p
      rw [turn]
      have := w.nonzero
      omega
    | i+2 =>
      have m := ih i (by omega) (by omega)
      have l := ih (i+1) (by omega) (by omega)
      have := w.step i hi
      rw [turn]
      omega

def fib : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | i+2 => fib i + fib (i+1)

theorem turn_fib (i : ℕ) : turn i+3 = 2*fib (i+3) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    match i with
    | 0 => rfl
    | 1 => rfl
    | i+2 =>
      have m := ih i (by omega)
      have l := ih (i+1) (by omega)
      rw [turn,show fib (i+2+3)=fib (i+3)+fib (i+1+3) from fib.eq_3 _]
      omega

theorem Walk.monotone (w : Walk n f c s) (i) (hi : i < n) :
    s i - turn i ≤ s (i+1) - turn (i+1) := by
  cases i with
  | zero =>
    have p := Forces.pairGap w.blank (w.positive 0 (by omega)) (w.positive 1 hi)
        (w.inc 0 hi) (w.change 0 hi) (w.forced 0 (by omega)) (w.forced 1 hi)
    change s 0 + 2 ≤ s 1 at p
    change s 0 - turn 0 ≤ s 1 - turn 1
    have a : turn 0 = 1 := rfl
    have b : turn 1 = 3 := rfl
    omega
  | succ i =>
    have m := w.bound i (by omega)
    have := w.step i hi
    change s (i+1) - turn (i+1) ≤ s (i+2) - turn (i+2)
    have p : turn (i+2) = turn i + turn (i+1) + 3 := turn.eq_3 i
    omega

theorem Walk.stability (w : Walk n f c s) (i j : ℕ) (hi : i+j ≤ n) :
    fib (j+1) * (s i - turn i) ≤ s (i+j) - turn (i+j) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    match j with
    | 0 => rw [show fib 1 = 1 by rfl,one_mul,Nat.add_zero]
    | 1 => rw [show fib 2 = 1 by rfl,one_mul]; exact w.monotone i hi
    | j+2 =>
      have m := ih j (by omega) (by omega)
      have l := ih (j+1) (by omega) (by omega)
      have h := w.step (i+j) hi
      have p : turn (i+j+2) = turn (i+j) + turn (i+j+1) + 3 := turn.eq_3 (i+j)
      have q := w.bound (i+j) (by omega)
      have r := w.bound (i+j+1) (by omega)
      rw [fib.eq_3 (j+1),Nat.add_mul]
      rw [← Nat.add_assoc] at l ⊢
      omega

#print axioms Walk.stability
end SumDial
