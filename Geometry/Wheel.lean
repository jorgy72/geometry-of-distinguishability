import Geometry.LaneNet
/-! The clock is an ordinary cyclic shift. A tape gives convenient natural
indices. Only locations 0,...,d-1 influence the first d locations. Words
are recorded newest first. -/
namespace Mirror
noncomputable section
abbrev Tape := ℕ → Pair

def kick (e : ℝ) (s : Bool) (a : Pair) : Pair :=
  (a.1+sig s*e,a.2-sig s*e)
def tick (d : ℕ) (f : Pair → Pair) (e : ℝ) (s : Bool) (w : Tape) : Tape
  | 0 => kick e s (f (w (d-1)))
  | i+1 => f (w i)
def play (d : ℕ) (f : Pair → Pair) (e : ℝ) : List Bool → Tape → Tape
  | [], w => w
  | s::l, w => tick d f e s (play d f e l w)

variable {d i : ℕ} {f : Pair → Pair} {e : ℝ} {w : Tape} {l : List Bool}

theorem play_append (d : ℕ) (f : Pair → Pair) (e : ℝ) (l u : List Bool) (w : Tape) :
    play d f e (l++u) w = play d f e l (play d f e u w) := by
  induction l with
  | nil => rfl
  | cons s l ih => rw [List.cons_append,play,play,ih]

theorem play_late (m : l.length ≤ i) :
    play d f e l w i = f^[l.length] (w (i-l.length)) := by
  induction l generalizing i with
  | nil => simp [play]
  | cons s l ih =>
    cases i with
    | zero => simp at m
    | succ i =>
      rw [List.length_cons] at m
      rw [play,tick,ih (by omega),List.length_cons,Function.iterate_succ_apply',
        Nat.succ_sub_succ_eq_sub]

theorem play_early (m : i < l.length) (k : l.length ≤ d) :
    play d f e l w i =
      f^[i] (kick e l[i] (f^[l.length-i] (w (d-(l.length-i))))) := by
  induction l generalizing i with
  | nil => simp at m
  | cons s l ih =>
    rw [List.length_cons] at k
    have w0 := m
    rw [List.length_cons] at w0
    cases i with
    | zero =>
      rw [play,tick,play_late (by omega : l.length ≤ d-1),List.getElem_cons_zero]
      simp only [Function.iterate_zero_apply,Nat.sub_zero,List.length_cons,
        Function.iterate_succ_apply',show d-1-l.length = d-(l.length+1) by omega]
    | succ i =>
      rw [play,tick,ih (by omega) (by omega),Function.iterate_succ_apply',
        List.getElem_cons_succ,List.length_cons,Nat.succ_sub_succ_eq_sub]

theorem play_round (s : Fin d → Bool) (w : Tape) (i : Fin d) :
    play d f e (List.ofFn s) w i =
      f^[(i:ℕ)] (kick e (s i) (f^[d-(i:ℕ)] (w i))) := by
  rw [play_early (by simp) (by simp),List.getElem_ofFn]
  simp [Nat.sub_sub_self i.isLt.le]

theorem play_next {h p : ℝ} {z : Fin d → Pair}
    (u : ∀ i : Fin d, w i = (coast h p)^[(i:ℕ)] (z i)) (s : Fin d → Bool) (i : Fin d) :
    play d (coast h p) e (List.ofFn s) w i =
      (coast h p)^[(i:ℕ)] (step ((base h p)^[d]) e (s i) (z i)) := by
  rw [play_round,u i,← Function.iterate_add_apply,Nat.sub_add_cancel i.isLt.le]
  have b : (coast h p)^[d] (z i) = both ((base h p)^[d]) (z i) :=
    both_it (base h p) d (z i)
  rw [b]
  rfl

#print axioms play_round
#print axioms play_next
end
end Mirror
