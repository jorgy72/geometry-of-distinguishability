import Geometry.Orbit
/-!
  Two tanh coordinates, a single shared stream of signs, opposite cues.
  Every list in this file records the most recent choice first.
-/
open Real
noncomputable section
namespace Duplex

def start (c : Bool) : Point := if c then onceStart else (-tanh (1/4),-tanh (1/4))
def drive (x : Point) (e : Bool) := (tanh (h*x.2+σ e),base x.1)
def run (w : List Bool) (c : Bool) := w.reverse.foldl drive (start c)
def first (w : List Bool) : Point := ((run w true).1,-(run w false).1)
def second (w : List Bool) : Point := ((run w true).2,-(run w false).2)

theorem base_odd (x : ℝ) : base (-x) = -base x := by
  rw [base,mul_neg,tanh_neg]; rfl

theorem branch_odd (x : ℝ) (e : Bool) : branch (!e) (-x) = -branch e x := by
  have a : σ (!e) = -(σ e) := by cases e <;> norm_num [σ]
  rw [branch,base_odd,a,mul_neg,← neg_add,tanh_neg]; rfl

theorem run0 : first []=onceStart ∧ second []=mapBase twiceStart := by
  have t : base (1/4/h) = tanh (1/4) := by
    rw [base,mul_div_cancel₀ _ hp.ne']
  simp [first,second,run,start,mapBase,onceStart,twiceStart]
  simpa using t.symm

theorem runstep (u v : Bool) (w : List Bool) (c : Bool) (x y : ℝ)
    (t : run w c = (x,base y)) :
    run (u::v::w) c = (branch u x,base (branch v y)) := by
  unfold run at *
  rw [List.reverse_cons,List.reverse_cons,List.foldl_append,List.foldl_append,t]
  rfl

theorem pairs (u v : List Bool) (t : u.length=v.length) :
    ∃ w : List Bool, w.length = 2*u.length ∧
      first w = replay u onceStart ∧
      second w = mapBase (replay v twiceStart) := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => exact ⟨[],rfl,run0.1,run0.2⟩
    | cons => simp at t
  | cons i u ih =>
    obtain _|⟨j,v⟩ := v
    · simp at t
    obtain ⟨w,l,a,b⟩ := ih v (by simpa using t)
    let x := replay u onceStart
    let y := replay v twiceStart
    have plus : run w true = (x.1,base y.1) :=
      Prod.ext (Prod.mk.inj a).1 (Prod.mk.inj b).1
    have minus : run w false = (-x.2,base (-y.2)) := by
      have q : -(run w false).1=x.2 := (Prod.mk.inj a).2
      have r : -(run w false).2=base y.2 := (Prod.mk.inj b).2
      rw [base_odd]
      exact Prod.ext (by simp; linarith) (by simp; linarith)
    have p0 := runstep i j w true _ _ plus
    have p1 := runstep i j w false _ _ minus
    rw [show branch i (-x.2)= -branch (!i) x.2 by simpa using branch_odd x.2 (!i),
        show branch j (-y.2)= -branch (!j) y.2 by simpa using branch_odd y.2 (!j),base_odd] at p1
    refine ⟨i::j::w,by simp only [List.length_cons]; omega,?_,?_⟩
    · simp only [first,p0,p1,neg_neg,replay]; rfl
    · simp only [second,p0,p1,neg_neg,mapBase,replay]; rfl

/-- Simultaneous control of both contributions in both copies. -/
theorem paired_control (m : ℕ) {p q r s : ℝ} (z : Target p q) (t : Target r s) :
    ∃ w : List Bool, w.length=2*m ∧
      close ((19/20)^m) (mapBase (first w)) (p,q) ∧
      close ((19/20)^m) (mapBase (second w)) (r,s) := by
  obtain ⟨u,hu,a⟩ := once m z
  obtain ⟨v,hv,b⟩ := twice m t
  obtain ⟨w,l,x,y⟩ := pairs u v (hu.trans hv.symm)
  exact ⟨w,by rw [l,hu],by rw [x];exact a,by rw [y];exact b⟩

#print axioms paired_control
end Duplex
