import Geometry.ThinPanel

/-! Strategies and their exact success counts on the uniform states. -/
namespace Twenty
open Finset Prices Budget
open scoped Classical
noncomputable section
set_option maxRecDepth 4096

def hasMinus (a : Addr) : Prop := a.2=zero ∧ a.1≠none
def pool (p : Palette) : Finset W :=
  univ.filter fun w => hasMinus (address w) ∨ Allowed p (name w)

theorem nGood (p : Palette) (h : p.labels.card=10) :
    #{x | Allowed p x} = 12 := by
  rw [card_filter,Fintype.sum_option]
  have w : (univ.filter (fun x : Lab => Allowed p (some x))) = insert p.last p.labels := by
    ext i
    simp [Allowed,or_comm]
  rw [sum_boole,w,card_insert_of_not_mem p.outside,h]
  simp [Allowed]

theorem nMinus : #{a | hasMinus a} = 63 := by
  rw [card_filter,Fintype.sum_prod_type,Fintype.sum_option]
  simp [hasMinus,csize]

/-- Reindex with an abstract summand before substituting the indicator.
This keeps reduction of the concrete million-state table out of the kernel. -/
private theorem sumByAddress (f : Addr → Option Lab → ℕ) :
    (∑ w : W, f (address w) (name w)) =
    ∑ a : Addr, ∑ x : Option Lab, ∑ _z : Bool, f a x := by
  calc
    _ = ∑ x : Option Lab, ∑ a : Addr, ∑ _z : Bool, f a x := by
      rw [← Equiv.sum_comp unpack (fun w => f (address w) (name w)), Fintype.sum_prod_type]
      refine sum_congr rfl fun x _ => ?_
      rw [Fintype.sum_prod_type]
      rfl
    _ = _ := sum_comm

private theorem poolSlice (p : Palette) (h : p.labels.card=10) (a : Addr) :
    (∑ x : Option Lab, ∑ _z : Bool, if hasMinus a ∨ Allowed p x then (1:ℕ) else 0) =
    24 + (if hasMinus a then 1000 else 0) := by
  by_cases v : hasMinus a
  · simp [v,lsize]
  · simp only [v,false_or,if_false,sum_const,card_univ,Fintype.card_bool,smul_eq_mul,
      ← mul_sum,sum_boole,nGood p h]
    norm_num

private theorem addSlice {Y : Type} (s : Finset Y) (P : Y → Prop) [DecidablePred P] (u v : ℕ) :
    (∑ y ∈ s, (u + if P y then v else 0)) = s.card * u + (s.filter P).card * v := by
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, smul_eq_mul, smul_eq_mul]

private theorem sliceNumber (u v : ℕ) (hu : u = 1024) (hv : v = 63) :
    u * 24 + v * 1000 = 87576 := by
  rw [hu, hv]

private theorem tallyPool :
    (∑ a : Addr, (24 + (if hasMinus a then 1000 else 0 : ℕ))) = 87576 := by
  refine (addSlice univ hasMinus 24 1000).trans ?_
  have a : (univ : Finset Addr).card = 1024 := card_univ.trans asize
  exact sliceNumber _ _ a nMinus

theorem nPool (p : Palette) (h : p.labels.card=10) : (pool p).card = 87576 := by
  unfold pool
  rw [card_filter, sumByAddress (fun a x => if hasMinus a ∨ Allowed p x then 1 else 0)]
  exact (sum_congr rfl (fun a _ => poolSlice p h a)).trans tallyPool

variable (d : Design)

private theorem admitted {X : Type} [Fintype X] (P : X → Prop) [DecidablePred P]
    {R : Finset X} (rs : R ⊆ univ.filter P) (x : X) (hx : x ∈ R) : P x :=
  (mem_filter.mp (rs hx)).2

theorem pool_plan (p : Palette) (h : p.labels.card=10) : Tree (table d true) (pool p) 20 := by
  apply start d true _ 10
  intro a R rs ha
  by_cases m : hasMinus a
  · rcases a with ⟨(_|i),t⟩
    · exact (m.2 rfl).elim
    have t0 : t = zero := m.1
    subst t
    obtain ⟨j,v⟩ := exists_minus i
    exact live_plan d v ha
  rw [← h]
  apply stripe_plan d p ha
  intro w hw
  have mh := admitted (X:=W) (fun u => hasMinus (address u) ∨ Allowed p (name u)) rs w hw
  change hasMinus (address w) ∨ Allowed p (name w) at mh
  rw [ha w hw] at mh
  exact mh.resolve_left m

theorem twenty_lower :
    ∃ u : Strategy W Test 20, 87576 ≤ #{i | output (table d true) i u = i} := by
  letI : Nonempty W := ⟨world origin none false⟩
  obtain ⟨p,h⟩ := short_palette
  rw [← nPool p h]
  exact from_score (pool_plan d p h)

private theorem win {X Q : Type} [Nonempty X] [Fintype X] {A : X → Q → Bool} {k : ℕ}
    (t : Tree A univ k) : ∃ u : Strategy X Q k, ∀ w, output A w u = w := by
  obtain ⟨u,h⟩ := strategy t
  exact ⟨u,fun w => h w (mem_univ w)⟩

theorem perfect : ∃ u : Strategy W Test 20, ∀ w, output (table d false) w u = w := by
  letI : Nonempty W := ⟨world origin none false⟩
  exact win (easy d)

#print axioms twenty_lower
#print axioms perfect
end
end Twenty
