import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! Elementary signed identity. The two families have the same numbers
    of joint hits on any nonempty list of at most three specified labels.
    The positive family supplies a cheap binary address. The negative
    family has at most one exception per test. Repetitions are intentional. -/

open Finset
namespace Twin
abbrev Word (m : ℕ) := Fin m → Bool
variable {m : ℕ}

def toggle (j : Fin m) (x : Word m) : Word m :=
  fun k => if k = j then !(x k) else x k

theorem invol (j : Fin m) : Function.Involutive (toggle j) := by
  intro x
  funext k
  by_cases e : k = j <;> simp [toggle,e]

def pair (a x : Word m) : Bool :=
  decide ((∑ k, (if a k ∧ x k then 1 else 0 : ℕ)) % 2 = 1)

theorem toggles (a x : Word m) (j : Fin m) :
    pair (toggle j a) x = (pair a x ^^ x j) := by
  let f (v : Word m) (k : Fin m) := if v k ∧ x k then (1:ℕ) else 0
  let z := ∑ k ∈ univ.erase j, f a k
  have A : (∑ k, f a k) = z + f a j :=
    (sum_erase_add _ _ (mem_univ _)).symm
  have B : (∑ k, f (toggle j a) k) = z + f (toggle j a) j := by
    rw [← sum_erase_add _ _ (mem_univ j)]
    congr 1
    refine sum_congr rfl fun k h => ?_
    simp [f,toggle,(mem_erase.mp h).1]
  change decide ((∑ k, f (toggle j a) k) % 2 = 1) =
    (decide ((∑ k, f a k) % 2 = 1) ^^ x j)
  rw [A,B]
  cases ea : a j <;> cases ex : x j <;> simp [f,toggle,ea,ex] <;>
    apply Bool.eq_iff_iff.mpr <;> simp <;> omega

def unit (j : Fin m) : Word m := fun i => decide (j = i)

theorem reads (j : Fin m) (i : Word m) : pair (unit j) i = i j := by
  have area : ∑ k, (if unit j k ∧ i k then 1 else 0 : ℕ) = if i j then 1 else 0 := by
    rw [sum_eq_single j]
    · simp [unit]
    · intro k _ ne
      simp [unit,Ne.symm ne]
    · simp
  unfold pair
  rw [area]
  cases i j <;> decide

def yes (x : Bool) : ℤ := if x then 1 else 0
def agree (x y : Bool) : ℤ := if x = y then 1 else 0
def delta (i j : Word m) : ℤ := if i=j then 1 else 0
def count (m : ℕ) : ℤ := Fintype.card (Word m)

theorem pair_balance (i j : Word m) :
    2*(∑ a : Word m, agree (pair a i) (pair a j)) =
    count m * (1+delta i j) := by
  by_cases he : i = j
  · subst j; simp [delta,count,agree]; ring
  obtain ⟨k,hk⟩ : ∃ k, i k ≠ j k := by
    by_contra! h; exact he (funext h)
  let f (a : Word m) := agree (pair a i) (pair a j)
  have one (a : Word m) : f a + f (toggle k a) = 1 := by
    unfold f
    rw [toggles,toggles]
    cases hi : i k <;> cases hj : j k <;> cases pair a i <;> cases pair a j <;>
      simp_all only [ne_eq,Bool.xor_false,Bool.xor_true,not_true_eq_false] <;> decide
  have perm : (∑ a, f (toggle k a)) = ∑ a, f a := Equiv.sum_comp (Function.Involutive.toPerm _ (invol k)) f
  have eq : (∑ a, (f a + f (toggle k a))) = count m := by
    simp only [one,sum_const,card_univ,nsmul_eq_mul,mul_one,count]
  rw [sum_add_distrib,perm] at eq
  change 2*(∑ a, f a) = _
  simp only [delta,he,if_false,add_zero,mul_one]
  linarith

abbrev Plus (m : ℕ) :=
  ((Word m × Bool) × Fin 4) ⊕ (Word m × Word m)
abbrev Minus (m : ℕ) :=
  ((Word m × Bool) × Word m) ⊕ (Word m × Fin 4)

def pos (i : Word m) : Plus m → Bool
  | .inl ((a,b),_) => pair a i ^^ b
  | .inr _ => true

def neg (i : Word m) : Minus m → Bool
  | .inl ((a,b),_) => decide (i=a) ^^ b
  | .inr _ => true

def triple (a b c : Bool) := yes a * yes b * yes c

theorem toggle_formula (x y z : Bool) :
    2*(∑ c : Bool, triple (x ^^ c) (y ^^ c) (z ^^ c)) =
      agree x y + agree x z + agree y z - 1 := by
  rw [Fintype.sum_bool]
  cases x <;> cases y <;> cases z <;> decide

theorem single_agree (i j a : Word m) :
    agree (decide (i=a)) (decide (j=a)) =
      1 - delta i a - delta j a + 2 * delta i j * delta i a := by
  unfold delta agree
  by_cases x : i=a <;> by_cases y : j=a <;> by_cases z : i=j <;>
    simp_all

theorem sum_delta (i : Word m) : ∑ a, delta i a = 1 := by simp [delta]

theorem single_sum (i j : Word m) :
    (∑ a, agree (decide (i=a)) (decide (j=a))) =
    count m - 2 + 2 * delta i j := by
  simp only [single_agree,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_delta,
    sum_const,nsmul_eq_mul,card_univ,mul_one,count]
  ring


def mass {V : Type} [Fintype V] (F : Word m → V → Bool) (i j k : Word m) :=
  ∑ p, triple (F i p) (F j p) (F k p)

theorem factor {D : Type} [Fintype D] (F : Word m → Word m → Bool) (i j k : Word m) :
    2 * (∑ p : (Word m × Bool) × D,
      triple (F i p.1.1 ^^ p.1.2) (F j p.1.1 ^^ p.1.2) (F k p.1.1 ^^ p.1.2)) =
    Fintype.card D * ((∑ a, agree (F i a) (F j a)) + (∑ a, agree (F i a) (F k a)) +
       (∑ a, agree (F j a) (F k a)) - count m) := by
  simp only [Fintype.sum_prod_type,sum_const,card_univ,nsmul_eq_mul,← mul_sum]
  rw [mul_left_comm]
  congr 1
  rw [mul_sum]
  simp only [toggle_formula,sum_sub_distrib,sum_add_distrib,sum_const,
    card_univ,nsmul_eq_mul,mul_one,count]


theorem signed_identity (i j k : Word m) : mass pos i j k = mass neg i j k := by
  let f := fun i a : Word m => pair a i
  let g := fun i a : Word m => decide (i=a)
  have p := factor (D := Fin 4) f i j k
  have n := factor (D := Word m) g i j k
  have add : (∑ _q : Word m × Word m, triple true true true) = count m*count m := by
    simp [triple,yes,count,Fintype.card_prod]
  have sub : (∑ _q : Word m × Fin 4, triple true true true) = count m*4 := by
    simp [triple,yes,count,Fintype.card_prod]
  simp only [g,single_sum] at n
  simp only [f,Fintype.card_fin,Nat.cast_ofNat] at p
  simp only [mass,Fintype.sum_sum_type,pos,neg,add,sub]
  have size : (Fintype.card (Word m):ℤ) = count m := rfl
  rw [size] at n
  linarith only [p,n,pair_balance i j,pair_balance i k,pair_balance j k]

#print axioms signed_identity
end Twin
