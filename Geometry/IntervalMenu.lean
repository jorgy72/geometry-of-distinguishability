import Geometry.RealLevels
import Mathlib.Data.Finset.Image
/-! Exact equivalence of budgets for arbitrary row selections, including
empty rows and the empty selection, with a common threshold interval. -/
namespace Mirror
noncomputable section
open Finset
variable {d n q l k : ℕ} {p z : ℝ} {w : Row d n → List Bool}
    {R : Row d n} {E : Fin n → ℝ} {F : ℝ → Fin n} {P : Row d n → Prop}

def cover (P : Row d n → Prop) (k : ℕ) :=
  ∃ s : Finset (Fin n), s.card ≤ k ∧ ∀ R, P R → ∃ j ∈ s, member R j

def available (L : Finset ℝ) : Change d → Prop
  | none => True
  | some (_,x) => x ∈ L ∧ |x| ≤ 1

def solves (test : ℝ → Pair → Prop) (q : ℕ) (w : Row d n → List Bool)
    (P : Row d n → Prop) (z : ℝ) (k : ℕ) :=
  ∃ L : Finset ℝ, L.card ≤ k ∧ ∀ R, P R →
    ∃ a : Change d, available L a ∧ test z (logit d q (w R) a)

theorem Sheet.lower (s : Sheet d q n l E F w) (h : guard d q n z)
    (t : solves detect q w P z k) : cover P k := by
  obtain ⟨L,b,a⟩ := t
  refine ⟨L.image F,card_image_le.trans b,?_⟩
  intro R m
  obtain ⟨e,j,g⟩ := a R m
  rcases e with _|⟨i,x⟩
  · exact False.elim (s.none R z h g)
  exact ⟨F x,mem_image_of_mem _ j.1,s.decode R z h x (Or.inr ⟨i,g⟩)⟩

theorem Sheet.upper (s : Sheet d q n l E F w) (h : guard d q n z)
    (t : cover P k) : solves correct q w P z k := by
  obtain ⟨L,b,a⟩ := t
  refine ⟨L.image E,card_image_le.trans b,?_⟩
  intro R m
  obtain ⟨j,g,r⟩ := a R m
  have v : 0 ≤ eta d n := by
    unfold eta size band
    positivity
  have y : |dial d (E j)-label d j| ≤ eta d n/2 := by
    rw [(s.levels j).2,sub_self,abs_zero]
    positivity
  obtain ⟨i,k⟩ := s.strong R z h j r (E j) y
  exact ⟨some (i,E j),⟨mem_image_of_mem _ g,(s.levels j).1⟩,k⟩

theorem relax (t : solves correct q w P z k) : solves detect q w P z k := by
  obtain ⟨L,b,a⟩ := t
  refine ⟨L,b,?_⟩
  intro R m
  obtain ⟨e,v,u⟩ := a R m
  exact ⟨e,v,Or.inl u⟩

theorem Sheet.budgets (s : Sheet d q n l E F w) (h : guard d q n z)
    (P : Row d n → Prop) (k : ℕ) :
    (solves detect q w P z k ↔ cover P k) ∧ (solves correct q w P z k ↔ cover P k) :=
  ⟨⟨s.lower h,fun t => relax (s.upper h t)⟩,⟨fun t => s.lower h (relax t),s.upper h⟩⟩

#print axioms Sheet.budgets
end
end Mirror
