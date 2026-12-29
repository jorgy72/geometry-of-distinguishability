import Geometry.ExactMenu
/-!
Bridge to the literal three-coordinate update, with a cue, a common binary
word, optional replacements, the opposite-input test, and two readouts.
-/
open Real
noncomputable section
namespace Coedit

structure Hidden where
  a : ℝ
  b : ℝ
  c : ℝ
  deriving Inhabited

def zero : Hidden := ⟨0,0,0⟩
def sign (i : Bool) : ℝ := if i then 1 else -1

def step (r : Hidden) (cue u v : ℝ) : Hidden :=
  ⟨tanh (Duplex.h*(r.b-r.c)+cue/4+(u+v)/2000+T*(u-v)/2),
   tanh (Duplex.h*(r.a-r.c)+cue/4-T*(u-v)/2),tanh (T*(u-v)/2)⟩

def during (r : Hidden) (s : Bool) := step r 0 (sign s) (sign s)
def before (w : List Bool) (i : Bool) :=
  w.reverse.foldl during (step zero (sign i) 0 0)
def write (r : Hidden) (e : Edit) : Hidden :=
  ⟨e.A.getD r.a,e.B.getD r.b,e.Z.getD r.c⟩
def testStep (w : List Bool) (e : Edit) (y i : Bool) :=
  step (write (before w i) e) 0 (sign y) (-(sign y))
def outputs (w : List Bool) (e : Edit) (y i : Bool) : ℝ × ℝ :=
  let r := testStep w e y i
  (gain*(r.b-r.a+r.c),1)

private def liftPair (r : Duplex.Point) : Hidden := ⟨r.1,r.2,0⟩

private theorem init (i : Bool) :
    step zero (sign i) 0 0 = liftPair (Duplex.start i) := by
  cases i <;>
    norm_num [step,zero,sign,Duplex.start,Duplex.onceStart,liftPair,neg_div,tanh_neg]

private theorem follows (w : List Bool) (r : Duplex.Point) :
    w.foldl during (liftPair r) = liftPair (w.foldl Duplex.drive r) := by
  induction w generalizing r with
  | nil => rfl
  | cons s w ih =>
    have k : during (liftPair r) s = liftPair (Duplex.drive r s) := by
      have eq : (sign s + sign s)/2000 = Duplex.σ s := by
        cases s <;> norm_num [sign,Duplex.σ]
      simp [during,step,liftPair,Duplex.drive,Duplex.base,eq]
    rw [List.foldl_cons,List.foldl_cons,k,ih]

theorem trajectory (w : List Bool) (i : Bool) :
    before w i = ⟨(Duplex.run w i).1,(Duplex.run w i).2,0⟩ := by
  rw [before,init,follows]
  rfl

theorem literal (w : List Bool) (e : Edit) (y i : Bool) :
    outputs w e y i = (response w e (shift y) i,1) := by
  have k : T*(sign y- -sign y)/2 = shift y := by
    cases y <;> simp [sign,shift] <;> ring
  have eq (a : ℝ) (u : Option ℝ) :
      Duplex.h * (u.getD a) = after (Duplex.h*a) u := by
    cases u <;> rfl
  simp only [outputs,testStep,step,write,trajectory,k]
  simp only [response,test,score,sideA,sideB,← eq,add_neg_cancel,zero_div,
    add_zero,mul_sub]

end Coedit
