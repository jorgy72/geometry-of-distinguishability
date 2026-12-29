import Geometry.Labeling
/-! One sequence per arbitrary union of d discrete intervals. The encoder
and decoder for positions can be chosen before the rows are specified. -/
namespace Mirror
noncomputable section
open Finset
variable {d n q l : ℕ} {p x z : ℝ} {w : List Bool} {R : Row d n} {j : Fin n}

def directedWrite (d q : ℕ) (w : List Bool) (x z : ℝ) :=
  ∃ i : Fin d, correct z (logit d q w (some (i,x)))
def response (d q : ℕ) (w : List Bool) (x z : ℝ) :=
  detect z (logit d q w none) ∨
  ∃ i : Fin d, detect z (logit d q w (some (i,x)))

theorem directedWrite_response {w : List Bool} (t : directedWrite d q w x z) : response d q w x z := by
  obtain ⟨i,h⟩ := t
  exact Or.inr ⟨i,Or.inl h⟩

theorem Tune.denied (a : Tune d q p) (b : 1 ≤ n) (r : Fits q R w)
    (t : guard d q n z) : ¬detect z (logit d q w none) :=
  fun k => a.no_write b r (a.scale_back t) (a.reject k)

theorem Tune.decoded (a : Tune d q p) (b : 1 ≤ n) (r : Fits q R w)
    (t : guard d q n z) (m : closest d (dial d x) j)
    (e : response d q w x z) : member R j := by
  rcases e with k|⟨i,k⟩
  · exact False.elim (a.denied b r t k)
  obtain ⟨u,v⟩ := a.force b r (a.scale_back t) (a.reject k)
  exact closest_member (i:=i) (a.positive b).1 m u v

theorem Tune.encodes (a : Tune d q p) (b : 1 ≤ n) (r : Fits q R w)
    (t : guard d q n z) (e : member R j) (m : |dial d x-label d j| ≤ eta d n/2) :
    directedWrite d q w x z := by
  obtain ⟨i,u,v⟩ := e
  obtain ⟨s,t0⟩ := clearance (R:=R) (i:=i) (a.positive b).1 u v m
  exact ⟨i,a.approve.mpr (fits_write r (a.scale_back t) s t0)⟩

theorem Tune.direct (a : Tune d q p) (b : 1 ≤ n) (r : Fits q R w)
    (t : guard d q n z) (e : dial d x=label d j) :
    response d q w x z ↔ member R j := by
  have i := (a.positive b).1
  refine ⟨a.decoded b r t ?_,fun m => directedWrite_response (a.encodes b r t m ?_)⟩
  · intro k
    rw [e,sub_self,abs_zero]
    exact abs_nonneg _
  rw [e,sub_self,abs_zero]
  positivity

structure Sheet (d q n l : ℕ) (E : Fin n → ℝ) (F : ℝ → Fin n)
    (input : Row d n → List Bool) : Prop where
  levels : ∀ j, |E j| ≤ 1 ∧ dial d (E j)=label d j
  length : ∀ R, (input R).length=d*(turns l+1)
  none : ∀ R z, guard d q n z → ¬detect z (logit d q (input R) Option.none)
  exactRow : ∀ R z, guard d q n z → ∀ j, response d q (input R) (E j) z ↔ member R j
  strong : ∀ R z, guard d q n z → ∀ j, member R j →
    ∀ x, |dial d x-label d j| ≤ eta d n/2 → directedWrite d q (input R) x z
  decode : ∀ R z, guard d q n z → ∀ x, response d q (input R) x z → member R (F x)

theorem Tune.sheet (a : Tune d q p) (b : 1 ≤ n) (e : n*d ≤ 2^l) :
    ∃ (E : Fin n → ℝ) (F : ℝ → Fin n) (input : Row d n → List Bool),
      Sheet d q n l E F input := by
  obtain ⟨E,j⟩ := Classical.axiomOfChoice (a.setting b)
  obtain ⟨F,k⟩ := nearest b d
  obtain ⟨input,r⟩ := Classical.axiomOfChoice (a.fits b e)
  exact ⟨E,F,input,j,fun R => (r R).1,fun R _ t => a.denied b (r R).2 t,
    fun R _ t i => a.direct b (r R).2 t (j i).2,
    fun R _ t _ m _ w => a.encodes b (r R).2 t m w,
    fun R _ t x h => a.decoded b (r R).2 t (k x) h⟩

#print axioms Tune.sheet
end
end Mirror
