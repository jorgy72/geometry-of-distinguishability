import Geometry.Examples
import Geometry.Admissible
import Geometry.Simplicity
/-! Upper-bound principles and the dense-label decoder. -/
namespace Twenty
open Finset Prices
open scoped Classical
variable {K X Q : Type}

def Panel (A : X → Q → Bool) (C : Finset Q) :=
  ∀ u v, (∀ q ∈ C, A u q = A v q) → u=v

theorem by_index [Fintype K] (A : X → Q → Bool) (p : K → Q)
    (id : ∀ u v, (∀ k, A u (p k) = A v (p k)) → u=v) :
    ∃ C, Panel A C ∧ C.card ≤ Fintype.card K :=
  ⟨univ.image p,fun u v e => id u v (fun k => e _ (mem_image_of_mem _ (mem_univ k))),
    card_image_le.trans (le_of_eq card_univ)⟩

theorem plan (A : X → Q → Bool) (R : Finset X) (p : K → Q) (C : Finset K)
    (id : ∀ u ∈ R, ∀ v ∈ R, (∀ k ∈ C, A u (p k) = A v (p k)) → u=v) :
    Tree A R C.card := by
  have h := Twin.survey A R p C 0
  rw [add_zero] at h
  apply h
  intro S hs known
  exact .leaf (card_le_one.mpr fun u hu v hv => id u (hs hu) v (hs hv)
    (fun k hk => known k hk u hu v hv))

theorem strategy [Nonempty X] {A : X → Q → Bool} {S : Finset X} {k : ℕ}
    (t : Tree A S k) :
    ∃ u : Budget.Strategy X Q k, ∀ i ∈ S, Budget.output A i u = i := by
  induction t with
  | @leaf S k h =>
    rcases eq_empty_or_nonempty S with e|⟨a,ha⟩
    · exact ⟨.guess (Classical.arbitrary X),by simp [e]⟩
    · exact ⟨.guess a,fun i hi => card_le_one.mp h a ha i hi⟩
  | step q _ ih =>
    choose u hu using ih
    exact ⟨.ask q u,fun i hi => hu (A i q) i (mem_filter.mpr ⟨hi,rfl⟩)⟩

theorem from_score [Fintype X] [DecidableEq X] [Nonempty X]
    {A : X → Q → Bool} {S : Finset X} {k : ℕ} (t : Tree A S k) :
    ∃ u : Budget.Strategy X Q k, S.card ≤ #{i | Budget.output A i u = i} := by
  obtain ⟨u,h⟩ := strategy t
  exact ⟨u,card_le_card fun i hi => mem_filter.mpr ⟨mem_univ _,h i hi⟩⟩

variable (d : Design)

theorem fixed_distinct {b : Bool} {C : Finset Test} (h : Panel (table d b) C) :
    Distinct (table d b) := by
  intro u v ne
  by_contra! same
  exact ne (h u v (fun i _ => same i))

theorem start (b : Bool) (S : Finset W) (r : ℕ)
    (finish : ∀ (a : Addr) (R : Finset W), R ⊆ S →
      (∀ w ∈ R, address w = a) → Tree (table d b) R r) :
    Tree (table d b) S (10+r) := by
  have h := Twin.survey (table d b) S (@Sum.inl Axis Padded) univ r
  rw [card_univ,axsize] at h
  apply h
  intro R rs seen
  rcases eq_empty_or_nonempty R with e|⟨w,hw⟩
  · exact .leaf (by simp [e])
  exact finish (address w) R rs fun u hu => read_inj
    (fun k => seen k (mem_univ _) u hu w hw)

theorem exists_plus (a : Addr) : ∃ j, live j false a = true := by
  rcases a with ⟨(_|i),t⟩
  · exact ⟨point 0,rfl⟩
  · exact ⟨i,by simp [live]⟩

theorem exists_minus (i : Chan) : ∃ j, live j true (some i,Budget.zero) = true := by
  have h : 0 < ∑ j : Chan, Twin.yes (alt j.val i.val) := by rw [cweight]; decide
  obtain ⟨j,hj⟩ := hit _ h
  exact ⟨j,by simp [live,alt_symm i.val j.val,hj]⟩

def binary (j : Chan) : Option (Fin 9) → Test
  | none => direct
  | some i => wire j (dense (point i) true)

theorem binary_read {b : Bool} {j : Chan} {a : Addr} (on : live j b a = true)
    (x : Option Lab) (z : Bool) (i : Fin 9) :
    table d b (world a x z) (binary j (some i)) = ((!bits x i) ^^ z) := by
  cases x <;> simp only [binary,at_gate,raw,dense,mark,side,Bool.xor_false,on,
    Bool.true_and,support,affine,point,Twin.reads,Bool.xor_true,bits,nilv]
  rfl

theorem live_plan {b : Bool} {a : Addr} {j : Chan}
    (on : live j b a = true) {R : Finset W} (ha : ∀ w ∈ R, address w = a) :
    Tree (table d b) R 10 := by
  have v := plan (table d b) R (binary j) univ
  rw [card_univ,Fintype.card_option,Fintype.card_fin] at v
  apply v
  intro u hu w hw eq
  have z : pad u = pad w := eq none (mem_univ _)
  have nm : name u = name w := by
    apply bits_inj
    funext i
    have f := eq (some i) (mem_univ _)
    change table d b (world (address u) (name u) (pad u)) (binary j (some i)) =
      table d b (world (address w) (name w) (pad w)) (binary j (some i)) at f
    rw [ha u hu,ha w hw,binary_read d on,binary_read d on,z] at f
    simpa using Bool.xor_left_inj.mp f
  change world (address u) (name u) (pad u) = world (address w) (name w) (pad w)
  rw [ha u hu,ha w hw,nm,z]

theorem easy : Tree (table d false) univ 20 := by
  apply start d false univ 10
  intro a R _ h
  obtain ⟨j,v⟩ := exists_plus a
  exact live_plan d v h

theorem easy_min {k : ℕ} (t : Tree (table d false) univ k) : 20 ≤ k := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
  have h := capacity _ t
  rw [card_univ,wsize] at h
  exact h

#print axioms easy
#print axioms easy_min
end Twenty
