import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
A moment bound for binary identification. W is the restricted world set.
All objects in this file are finite. No numerical linear algebra.
-/
open Finset
noncomputable section
namespace Prices
variable {W Q J : Type} [Fintype W] [Fintype Q] [Fintype J]

def val (a : Bool) : ℝ := if a then 1 else 0

def law (p : ℕ) (A B : W → Q → Bool) :=
  ∀ (x : Fin p → W) (y : Fin p → Bool),
    #{c | (fun i => A (x i) c) = y} = #{c | (fun i => B (x i) c) = y}

def score (A : W → Q → Bool) (v : W → ℝ) (c : Q) :=
  ∑ i, v i * val (A i c)


omit [Fintype W] in
theorem same_products {A B : W → Q → Bool} {p : ℕ}
    (same : law p A B) (x : Fin p → W) :
    (∑ c, ∏ j, val (A (x j) c)) = ∑ c, ∏ j, val (B (x j) c) := by
  let f (y : Fin p → Bool) := ∏ j, val (y j)
  have total (C : W → Q → Bool) :
      (∑ c, ∏ j, val (C (x j) c)) =
      ∑ y, (#{c | (fun i => C (x i) c) = y} : ℝ) * f y := by
    let g (c : Q) := fun i => C (x i) c
    change (∑ c, f (g c)) = _
    rw [← Finset.sum_fiberwise univ g (fun c => f (g c))]
    refine sum_congr rfl fun y _ => ?_
    calc
      _ = ∑ _c ∈ univ.filter (fun c => g c = y), f y := by
        exact sum_congr rfl fun c hc => congrArg f (mem_filter.mp hc).2
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  rw [total A,total B]
  exact sum_congr rfl fun y _ => by rw [same x y]


theorem expansion (A : W → Q → Bool) (v : W → ℝ) (p : ℕ) :
    (∑ c, score A v c ^ p) =
    ∑ x : Fin p → W, (∏ j, v (x j)) * ∑ c, ∏ j, val (A (x j) c) := by
  classical
  calc
    _ = ∑ c, ∑ x : Fin p → W, ∏ j, v (x j) * val (A (x j) c) := by
      refine sum_congr rfl fun c _ => ?_
      have z := Fintype.prod_sum (κ := fun _ : Fin p => W)
        (fun (_ : Fin p) i => v i * val (A i c))
      simpa only [prod_const,card_univ,Fintype.card_fin,score] using z
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun c _ => prod_mul_distrib

theorem transfer {A B : W → Q → Bool} {p : ℕ}
    (same : law p A B) (hp : Even p) (v : W → ℝ) :
    (∑ c, |score A v c| ^ p) = ∑ c, |score B v c| ^ p := by
  simp only [hp.pow_abs,expansion]
  exact sum_congr rfl fun x _ => by rw [same_products same x]

def Light (B : W → Q → Bool) (b : ℝ) :=
  ∀ c, ∃ a : Bool, (#{i | B i c ≠ a} : ℝ) ≤ b

omit [Fintype Q] in
theorem one_bound (B : W → Q → Bool) (u : W → ℝ) (hu : ∑ i, u i = 0)
    (c : Q) (a : Bool) :
    |score B u c| ≤ ∑ i ∈ univ.filter (fun i => B i c ≠ a), |u i| := by
  have rep : score B u c = ∑ i, u i * (val (B i c) - val a) := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul,hu,zero_mul,sub_zero,score]
  rw [rep,sum_filter]
  refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun i _ => ?_)
  cases a <;> cases hi : B i c <;> simp [val,hi]

omit [Fintype Q] in
theorem many_bound {B : W → Q → Bool} (v : J → W → ℝ)
    (h0 : ∀ j, ∑ i, v j i = 0)
    (h1 : ∀ i, ∑ j, |v j i| ≤ 2) {b : ℝ} (hb : Light B b)
    (c : Q) : ∑ j, |score B (v j) c| ≤ 2*b := by
  obtain ⟨a, ha⟩ := hb c
  refine (sum_le_sum fun j _ => one_bound B (v j) (h0 j) c a).trans ?_
  rw [sum_comm]
  refine (sum_le_sum fun i _ => h1 i).trans ?_
  rw [sum_const,nsmul_eq_mul]
  linarith


theorem powers {f : J → ℝ} (hf : ∀ j, 0 ≤ f j) (p : ℕ) :
    ∑ j, f j ^ (p+1) ≤ (∑ j, f j) ^ (p+1) := by
  rw [pow_succ,mul_sum]
  refine sum_le_sum fun j hj => ?_
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (hf j) (single_le_sum (fun i _ => hf i) hj) _) (hf j)


theorem price {A B : W → Q → Bool} {p : ℕ}
    (same : law (p+1) A B) (hp : Even (p+1))
    (v : J → W → ℝ) (h0 : ∀ j, ∑ i, v j i = 0)
    (h1 : ∀ i, ∑ j, |v j i| ≤ 2) {b : ℝ} (hb : Light B b)
    (q : J → Q) :
    ∑ j, |score A (v j) (q j)| ^ (p+1) ≤ (Fintype.card Q : ℝ)*(2*b)^(p+1) := by
  calc
    _ ≤ ∑ j, ∑ c, |score A (v j) c| ^ (p+1) := by
      refine sum_le_sum fun j _ => ?_
      exact single_le_sum (f := fun c => |score A (v j) c| ^ (p+1))
        (fun c _ => by positivity) (mem_univ (q j))
    _ = ∑ c, ∑ j, |score B (v j) c| ^ (p+1) := by
      rw [sum_comm (s := (univ : Finset Q))]
      exact sum_congr rfl fun j _ => transfer same hp _
    _ ≤ ∑ _c : Q, (2*b)^(p+1) := by
      refine sum_le_sum fun c _ => ?_
      refine (powers (fun j => abs_nonneg (score B (v j) c)) p).trans ?_
      exact pow_le_pow_left₀ (sum_nonneg fun j _ => abs_nonneg _)
        (many_bound v h0 h1 hb c) _
    _ = _ := by simp [nsmul_eq_mul]



-- Tangent inequality for t ↦ t^(n+1). It also gives the elementary power mean.
theorem tangent {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (n : ℕ) :
    ((n+1:ℝ)*x - n*a)*a^n ≤ x^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have zp : 0 ≤ ((n:ℝ)+1)*(x-a)^2*a^n := by positivity
    push_cast
    calc
      _ = (((n:ℝ)+1)*x - n*a)*a^n*x - ((n:ℝ)+1)*(x-a)^2*a^n := by
        rw [pow_succ a]; ring
      _ ≤ (((n:ℝ)+1)*x - n*a)*a^n*x := sub_le_self _ zp
      _ ≤ _ := by rw [pow_succ x (n+1)]; exact mul_le_mul_of_nonneg_right ih hx

theorem mean {x : J → ℝ} (hx : ∀ j, 0 ≤ x j) {a : ℝ} (ha : 0 ≤ a)
    (hl : (Fintype.card J : ℝ)*a ≤ ∑ j, x j) (n : ℕ) :
    (Fintype.card J : ℝ) * a^(n+1) ≤ ∑ j, (x j)^(n+1) := by
  refine le_trans ?_ (sum_le_sum fun j _ => tangent ha (hx j) n)
  rw [← sum_mul,sum_sub_distrib, ← mul_sum, sum_const,card_univ,nsmul_eq_mul]
  have e : (Fintype.card J : ℝ) * a ≤
      ((n:ℝ)+1)*(∑ j, x j) - Fintype.card J*(n*a) := by
    nlinarith [mul_le_mul_of_nonneg_left hl (show 0 ≤ (n:ℝ)+1 by positivity)]
  rw [pow_succ',← mul_assoc]
  exact mul_le_mul_of_nonneg_right e (by positivity)

def dot (S : Finset W) (i : W) : ℝ := by
  classical
  exact if i ∈ S then 1 else 0

theorem dots (S : Finset W) : (∑ i, dot S i) = S.card := by
  classical
  simp [dot,sum_boole]


def ctr (S : Finset W) (i : W) : ℝ := dot S i - S.card / (Fintype.card W : ℝ)

theorem centered (S : Finset W) [Nonempty W] : (∑ i, ctr S i) = 0 := by
  have nw : (Fintype.card W : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [ctr,sum_sub_distrib,dots,sum_const,card_univ,nsmul_eq_mul]
  field_simp

theorem bounded (S : J → Finset W) (h : ∀ i, ∑ j, dot (S j) i ≤ 1) (i : W) :
    ∑ j, |ctr (S j) i| ≤ 2 := by
  classical
  have cap : (∑ j, ((S j).card : ℝ)) ≤ (Fintype.card W : ℝ) := by
    simp only [← dots]
    rw [sum_comm]
    exact (sum_le_sum (fun i _ => h i)).trans (by simp)
  have nw : (0:ℝ) < Fintype.card W := by
    letI : Nonempty W := ⟨i⟩
    exact_mod_cast Fintype.card_pos
  refine (sum_le_sum (fun j _ => abs_sub (dot (S j) i)
    ((S j).card / (Fintype.card W : ℝ)))).trans ?_
  have pos : ∀ j, 0 ≤ dot (S j) i := by intro j; unfold dot; split <;> norm_num
  have nonneg (j) : 0 ≤ ((S j).card:ℝ) / Fintype.card W := by positivity
  simp only [sum_add_distrib,abs_of_nonneg (pos _),abs_of_nonneg (nonneg _)]
  simp only [div_eq_mul_inv,← sum_mul]
  rw [← div_eq_mul_inv]
  linarith [(div_le_one nw).mpr cap,h i]


omit [Fintype Q] in
theorem separates [Nonempty W] (A : W → Q → Bool) (S : Finset W) (q : Q)
    (a : Bool) (ha : ∀ i ∈ S, A i q = a)
    (hl : (Fintype.card W : ℝ) / 4 ≤ (#{i | A i q ≠ a} : ℝ)) :
    (S.card : ℝ) / 4 ≤ |score A (ctr S) q| := by
  classical
  let d (i : W) := val (A i q) - val a
  have drop : ∀ i, dot S i * d i = 0 := by
    intro i
    by_cases h : i ∈ S
    · simp [d,ha i h]
    · simp [dot,h]
  have rep : score A (ctr S) q = ∑ i, ctr S i * d i := by
    simp only [d,mul_sub,sum_sub_distrib,← sum_mul,centered,zero_mul,sub_zero,score]
  have size : |∑ i, d i| = (#{i | A i q ≠ a} : ℝ) := by
    let b := fun i => if A i q ≠ a then (1:ℝ) else 0
    have sum_b : ∑ i, b i = (#{i | A i q ≠ a} : ℝ) := by
      exact sum_boole (fun i => A i q ≠ a) univ
    have e (i) : d i = (if a then (-1:ℝ) else 1) * b i := by
      unfold d b val
      cases a <;> cases A i q <;> norm_num
    simp only [e,← mul_sum,sum_b,abs_mul]
    cases a <;> simp
  have nw : (0:ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
  have coeff : 0 ≤ (S.card:ℝ) / Fintype.card W := by positivity
  rw [rep]
  simp only [ctr,sub_mul,drop,sum_sub_distrib,sum_const_zero,zero_sub,sum_neg_distrib,
    ← mul_sum,abs_neg,abs_mul,size,abs_of_nonneg coeff]
  have e := mul_le_mul_of_nonneg_left hl coeff
  refine le_trans ?_ e
  apply le_of_eq
  field_simp

/-- Finite form of the catalogue lower bound. Here j enumerates the pieces cut
    away along the larger-child path on W. This interface deliberately exposes
    the hypotheses needed of that path, including the amount of mass lost. -/
theorem catalogue [Nonempty W] [Nonempty J] {p : ℕ} {A B : W → Q → Bool}
    (same : law (p+1) A B) (pe : Even (p+1)) (b : ℝ) (hb : Light B b)
    (S : J → Finset W) (q : J → Q) (a : J → Bool)
    (hd : ∀ i, ∑ j, dot (S j) i ≤ 1)
    (cover : (Fintype.card W : ℝ)/2 ≤ ∑ j, ((S j).card:ℝ))
    (agree : ∀ j, ∀ i ∈ S j, A i (q j) = a j)
    (opp : ∀ j, (Fintype.card W : ℝ)/4 ≤ (#{i | A i (q j) ≠ a j} : ℝ)) :
    (Fintype.card J : ℝ) * ((Fintype.card W:ℝ) / (8*Fintype.card J))^(p+1)
      ≤ (Fintype.card Q : ℝ) * (2*b)^(p+1) := by
  have positive : (0:ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  refine le_trans ?_ (price same pe (fun j => ctr (S j)) (fun j => centered (S j))
    (bounded S hd) hb q)
  apply mean (fun j => abs_nonneg _) (by positivity)
  refine le_trans ?_ (sum_le_sum (fun j _ => separates A (S j) (q j) (a j) (agree j) (opp j)))
  have eq : (Fintype.card J : ℝ) * ((Fintype.card W:ℝ) / (8*Fintype.card J)) =
      (Fintype.card W:ℝ) / 8 := by field_simp; ring
  rw [eq]
  simp only [div_eq_mul_inv,← sum_mul]
  linarith

#print axioms transfer
#print axioms price
#print axioms catalogue
end Prices
