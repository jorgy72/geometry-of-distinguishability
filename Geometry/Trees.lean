import Geometry.Moments
import Mathlib.Algebra.BigOperators.Fin

/-! A finite theorem from labeled row laws to a lower bound on catalogue size.
    The parameters k,t encode the size of a hard subtree.
    e,h encode the tail and initial part of the easy tree. -/
open Finset
noncomputable section
namespace Prices
variable {W Q : Type} (A : W → Q → Bool)

def part (S : Finset W) (c : Q) (a : Bool) :=
  S.filter (fun i => A i c = a)

theorem total_parts (S : Finset W) (c : Q) (a : Bool) :
    (part A S c a).card + (part A S c (!a)).card = S.card := by
  have eq : part A S c (!a) = S.filter (fun i => ¬ A i c = a) := by
    ext i
    simp only [part,mem_filter]
    cases a <;> cases A i c <;> simp
  rw [eq]
  exact filter_card_add_filter_neg_card_eq_card _


/-- Existence of a decision tree of worst-case depth at most d. -/
inductive Tree : Finset W → ℕ → Prop
  | leaf {S d} (h : S.card ≤ 1) : Tree S d
  | step {S d} (c : Q) (go : ∀ a, Tree (part A S c a) d) : Tree S (d+1)

def Distinct := ∀ i j, i ≠ j → ∃ c, A i c ≠ A j c

theorem capacity {S : Finset W} {d : ℕ} (T : Tree A S d) : S.card ≤ 2^d := by
  induction T with
  | @leaf S d h => exact h.trans (Nat.one_le_pow d 2 (by decide))
  | @step S d c go ih =>
    have z := total_parts A S c false
    simp only [Bool.not_false] at z
    rw [pow_succ]
    have h0 := ih false
    have h1 := ih true
    omega


theorem cheap {S : Finset W} (sep : Distinct A) {d : ℕ} (h : S.card ≤ d+1) :
    Tree A S d := by
  induction d generalizing S with
  | zero => exact .leaf h
  | succ d ih =>
    by_cases small : S.card ≤ 1
    · exact .leaf small
    obtain ⟨i,hi,j,hj,diff⟩ := one_lt_card.mp (Nat.lt_of_not_ge small)
    obtain ⟨c,nc⟩ := sep i j diff
    apply Tree.step c
    intro a
    apply ih
    have sub : part A S c a ⊂ S := by
      apply filter_ssubset.mpr
      by_cases ci : A i c = a
      · exact ⟨j,hj,fun cj => nc (ci.trans cj.symm)⟩
      · exact ⟨i,hi,ci⟩
    have := card_lt_card sub
    omega


theorem core {S : Finset W} {t b k : ℕ} (sep : Distinct A)
    (size : S.card ≤ k+t*b) (hard : ¬ Tree A S (t+k)) :
    ∃ R : Finset W, k < R.card ∧
    ∀ c : Q, ∃ a : Bool, (R.filter (fun i => A i c ≠ a)).card ≤ b := by
  induction t generalizing S with
  | zero =>
    exfalso
    apply hard
    apply cheap A sep
    simp at size
    omega
  | succ t ih =>
    by_cases few : S.card ≤ k
    · exact (hard (cheap A sep (by omega))).elim
    by_cases win : ∀ c : Q, ∃ a : Bool, (S.filter (fun i => A i c ≠ a)).card ≤ b
    · exact ⟨S,by omega,win⟩
    push_neg at win
    obtain ⟨c,hs⟩ := win
    have missing : ∃ a, ¬ Tree A (part A S c a) (t+k) := by
      by_contra! both
      apply hard
      rw [Nat.succ_add]
      exact Tree.step c both
    obtain ⟨a,ha⟩ := missing
    apply ih (S := part A S c a) _ ha
    have total := filter_card_add_filter_neg_card_eq_card (s := S) (fun i => A i c = a)
    have hx := hs a
    simp only [ne_eq] at hx
    unfold part
    rw [Nat.succ_mul] at size
    omega

theorem narrow {S : Finset W} {d : ℕ} (T : Tree A S d)
    {V : Type} (f : V → W) (inj : Function.Injective f)
    (R : Finset V) (sub : ∀ i ∈ R, f i ∈ S) :
    Tree (fun i c => A (f i) c) R d := by
  induction T generalizing R with
  | leaf h =>
    exact Tree.leaf ((card_le_card_of_injOn f sub inj.injOn).trans h)
  | step c _ ih =>
    apply Tree.step c
    intro a
    apply ih a
    intro i hi
    obtain ⟨mem,eq⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨sub i mem,eq⟩

variable [Fintype W]

def Pieces (S : Finset W) (h : ℕ) :=
  ∃ (D : Fin h → Finset W) (c : Fin h → Q) (a : Fin h → Bool),
    (∀ i, ∑ j, dot (D j) i ≤ dot S i) ∧
    ((S.card:ℝ) ≤ (Fintype.card W:ℝ)/2 + ∑ j, ((D j).card:ℝ)) ∧
    (∀ j, ∀ i ∈ D j, A i (c j) = a j) ∧
    (∀ j, (Fintype.card W:ℝ)/4 ≤ (#{i | A i (c j) ≠ a j} : ℝ))

theorem peel {h e : ℕ} (last : 2*2^e ≤ Fintype.card W)
    (S : Finset W) (T : Tree A S (e+h))
    (large : Fintype.card W < 2*S.card) :
    Pieces A S h := by
  classical
  induction h generalizing S with
  | zero =>
    have hc := capacity A T
    simp only [Nat.add_zero] at hc
    omega
  | succ h ih =>
    have gt : 1 < S.card := by
      have := Nat.one_le_pow e 2 (by decide)
      omega
    rw [Nat.add_succ] at T
    obtain ⟨c,nextT⟩ : ∃ c, ∀ a, Tree A (part A S c a) (e+h) := by
      cases T with
      | leaf hc => omega
      | step c go => exact ⟨c,go⟩
    obtain ⟨a,small⟩ : ∃ a, (part A S c a).card ≤ (part A S c (!a)).card := by
      by_cases cmp : (part A S c false).card ≤ (part A S c true).card
      · exact ⟨false,cmp⟩
      · exact ⟨true,Nat.le_of_not_ge cmp⟩
    let U := part A S c a
    let V := part A S c (!a)
    have size : U.card + V.card = S.card := total_parts A S c a
    have vlarge : (Fintype.card W:ℝ)/4 ≤ (#{i | A i c ≠ a} : ℝ) := by
      have sub : V ⊆ univ.filter (fun i => A i c ≠ a) := by
        intro i hi
        have eq : A i c = !a := (mem_filter.mp hi).2
        exact mem_filter.mpr ⟨mem_univ _,by rw [eq]; cases a <;> decide⟩
      have hv : U.card ≤ V.card := small
      have he := card_le_card sub
      have nat : Fintype.card W ≤ 4*(univ.filter (fun i => A i c ≠ a)).card := by omega
      rw [div_le_iff₀ (by norm_num : (0:ℝ)<4),mul_comm]
      exact_mod_cast nat
    have rest : Pieces A V h := by
      by_cases big : Fintype.card W < 2*V.card
      · exact ih V (nextT (!a)) big
      refine ⟨fun _ => ∅,fun _ => c, fun _ => a,?_,?_,?_,fun _ => vlarge⟩
      · intro i
        by_cases hV : i ∈ V <;> simp [dot,hV]
      · have nr : 2*(V.card:ℝ) ≤ Fintype.card W := by exact_mod_cast Nat.le_of_not_gt big
        simp
        linarith
      · simp
    obtain ⟨D,f,z,hd,hcov,hf,hz⟩ := rest
    refine ⟨Fin.cons (α := fun _ => Finset W) U D,
      Fin.cons (α := fun _ => Q) c f,
      Fin.cons (α := fun _ => Bool) a z,?_,?_,?_,?_⟩
    · intro i
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      apply (add_le_add_left (hd i) (dot U i)).trans
      apply le_of_eq
      simp only [U,V,part,dot,mem_filter]
      by_cases hx : i ∈ S
      · cases a <;> cases A i c <;> simp [hx]
      · simp [hx]
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ]
      have he : (U.card:ℝ) + V.card = S.card := by exact_mod_cast size
      linarith
    · intro j
      cases j using Fin.cases with
      | zero =>
        exact fun i hi => (mem_filter.mp hi).2
      | succ j => exact hf j
    · intro j
      cases j using Fin.cases with
      | zero => exact vlarge
      | succ j => exact hz j


variable [Fintype Q]

/-- Parameterized catalogue bound for two complete experiments. Let the easy
    tree have depth at most e+h+1. The hard table separates states, but cannot
    have depth at most t+k. The bound uses only a p-wise law on named worlds
    for a positive even p, sampled at a single uniform probe. -/
theorem tree_price (B : W → Q → Bool) {p b t k e h : ℕ}
    (same : law (p+1) A B) (even : Even (p+1))
    (sep : Distinct B) (easy : Tree A univ (e+h+1))
    (hard : ¬ Tree B univ (t+k))
    (size : Fintype.card W ≤ k+t*b)
    (endpoints : 2*2^e ≤ k+1) :
    ((h+1:ℕ):ℝ) * (((k+1:ℕ):ℝ)/(8*((h+1:ℕ):ℝ)))^(p+1)
      ≤ (Fintype.card Q : ℝ)*(2*b)^(p+1) := by
  classical
  obtain ⟨R,hR,flat⟩ := core B (by exact sep) (by simpa only [card_univ] using size) hard
  let W' := {i // i ∈ R}
  let A' : W' → Q → Bool := fun i c => A i.val c
  let B' : W' → Q → Bool := fun i c => B i.val c
  have hW : k+1 ≤ Fintype.card W' := by
    unfold W'
    rw [Fintype.card_coe]
    exact hR
  letI : Nonempty W' := Fintype.card_pos_iff.mp (by omega)
  have ll : law (p+1) A' B' := fun x y => same (fun i => (x i).val) y
  have bb : Light B' (b:ℝ) := by
    intro c
    obtain ⟨a,ha⟩ := flat c
    use a
    have small : #{i : W' | B' i c ≠ a} ≤ b := by
      refine le_trans ?_ ha
      refine card_le_card_of_injOn (fun i => i.val) ?_ Subtype.val_injective.injOn
      intro i hi
      exact mem_filter.mpr ⟨i.property,(mem_filter.mp hi).2⟩
    exact_mod_cast small
  have narrowed : Tree A' univ (e+(h+1)) := by
    rw [← Nat.add_assoc]
    exact narrow A easy (fun i : W' => i.val) Subtype.val_injective univ (fun _ _ => mem_univ _)
  have pos : 0 < Fintype.card W' := Fintype.card_pos
  obtain ⟨S,c,a,dis,cv,ac,op⟩ := peel A' (endpoints.trans hW) univ narrowed
    (by rw [card_univ]; omega)
  have ds : ∀ i, ∑ j, dot (S j) i ≤ 1 := by
    intro i; simpa [dot] using dis i
  rw [card_univ] at cv
  have mc : (Fintype.card W':ℝ)/2 ≤ ∑ j, ((S j).card:ℝ) := by linarith
  have bound := catalogue ll even (b:ℝ) bb S c a ds mc ac op
  rw [Fintype.card_fin] at bound
  refine le_trans ?_ bound
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine pow_le_pow_left₀ (by positivity) ?_ _
  exact div_le_div_of_nonneg_right (by exact_mod_cast hW) (by positivity)

#print axioms core
#print axioms peel
#print axioms tree_price
end Prices
