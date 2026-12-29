import Geometry.Turns
/-! Express the physical network directly. A pair stores two ordinary
states, one for each cue. Reflected coordinates are used only in the proof. -/
namespace Mirror
noncomputable section
open Real

def pairCue (d : ℕ) : Tape := fun _ => (tanh (theta d),tanh (-(theta d)))
def issue (h a : ℝ) (x : Pair) : Pair := (tanh (h*x.1+a),tanh (h*x.2+a))
def signal (d : ℕ) (s : Bool) (w : Tape) : Tape
  | 0 => issue (H d) (delta d*sig s) (w (d-1))
  | i+1 => issue (H d) 0 (w i)
def history (d : ℕ) : List Bool → Tape
  | [] => pairCue d
  | s::l => signal d s (history d l)

def signed (h p : ℝ) (x : Pair) : Pair := (tanh (h*p*x.1),-tanh (h*p*x.2))
def naturalPair (d : ℕ) (l : List Bool) (i : Fin d) : Pair :=
  let y := issue (H d) 0 (history d l i)
  (y.1,-y.2)

variable {p h : ℝ} {d q : ℕ}

theorem signed_step (m : 0 < h) (r : 0 < p) (a : ℝ) (s : Bool) (x : Pair) :
    issue h (a*sig s) (signed h p x) =
    signed h p (kick (a/(h*p)) s (coast h p x)) := by
  have l := mul_pos m r
  have g (z : ℝ) : h*p*base h p z=h*tanh (h*p*z) := by
    rw [base,mul_assoc,mul_div_cancel₀ _ r.ne']
  have j : h*p*(sig s*(a/(h*p)))=a*sig s := by field_simp; ring
  simp only [issue,signed,kick,coast,both,mul_add,mul_sub,g,j]
  rw [← tanh_neg (h*tanh (h*p*x.2) - a*sig s)]
  congr 2
  ring

theorem signed_coast (m : 0 < h) (r : 0 < p) (x : Pair) :
    issue h 0 (signed h p x) = signed h p (coast h p x) := by
  simpa [kick] using signed_step m r 0 true x

theorem signed_output (r : 0 < p) (x : Pair) :
    ((signed h p (coast h p x)).1,-(signed h p (coast h p x)).2) =
    deliver h p 2 x := by
  simp only [signed,coast,both,neg_neg,deliver,undriven]
  have g (z : ℝ) : p*base h p z=tanh (h*p*z) := by
    rw [base,mul_div_cancel₀ _ r.ne']
  rw [show (2:ℕ)=1+1 by decide]
  simp only [Function.iterate_succ_apply',Function.iterate_zero_apply,g]

theorem Tune.history (a : Tune d q p) (l : List Bool) (i : ℕ) :
    history d l i = signed (H d) p (rings d p l i) := by
  have m := a.atp.hp
  have r := a.atp.pos
  induction l generalizing i with
  | nil =>
    simp only [Mirror.history,pairCue,rings,play,source,signed,
      mul_div_cancel₀ _ (mul_pos m r).ne',tanh_neg]
  | cons s l ih =>
    cases i with
    | zero =>
      rw [Mirror.history,signal,ih,signed_step m r]
      rfl
    | succ i =>
      rw [Mirror.history,signal,ih,signed_coast m r]
      rfl

theorem Tune.output (a : Tune d q p) (l : List Bool) (i : Fin d) :
    naturalPair d l i = deliver (H d) p 2 (rings d p l i) := by
  simp only [naturalPair,a.history,signed_coast a.atp.hp a.atp.pos,signed_output a.atp.pos]

#print axioms Tune.output
end
end Mirror
