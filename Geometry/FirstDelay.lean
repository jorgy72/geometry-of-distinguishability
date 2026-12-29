import Geometry.Schedule
namespace SumDial
variable {n : ℕ} {s f c : ℕ → ℕ}

def shifted (i) := turn i + 2*fib (i+1)

theorem shiftedRec (i) :
    shifted (i+2) = shifted i + shifted (i+1) + 3 := by
  have e : fib (i+2+1) = fib (i+1) + fib (i+1+1) := fib.eq_3 _
  unfold shifted
  rw [turnRec,e]
  omega

theorem singleCost (M : ℕ) :
    (∃ f c s, Walk 0 f c s ∧ turn 0 < s 0 ∧ s 0 ≤ M) ↔ 2 ≤ M := by
  constructor
  · rintro ⟨_,_,s,_,u,p⟩
    change 1 < s 0 at u
    omega
  · intro m
    let g : ℕ → ℕ := fun u => if u=0 then 0 else 1
    have w : Walk 0 g hue (fun _ => 2) := by
      refine ⟨rfl,by decide,fun i _ => huePos i, fun j h => by omega, fun i _ => hueDiff i,?_⟩
      intro i h
      rw [show i=0 by omega]
      change Forces 2 g 1 2
      apply ofPairs (by decide)
      intro u v e
      dsimp [g]
      split <;> split <;> omega
    exact ⟨_,_,_,w,by decide,m⟩

theorem Walk.five (w : Walk n f c s) (hn : 1 ≤ n) (h : turn 0 < s 0) : 5 ≤ s 1 := by
  change 1 < s 0 at h
  have a := w.forced 0 (by omega)
  have b := w.forced 1 hn
  have p : s 0+2 ≤ s 1 := Forces.pairGap w.blank (w.positive 0 (by omega))
       (w.positive 1 hn) (w.inc 0 hn) (w.change 0 hn) a b
  by_contra bad
  have q := a.self (by omega)
  have u : f (s 0) ≠ c 1 := by rw [q];exact w.change 0 hn
  exact u (b.pair _ _ (by omega) u)

theorem Walk.firstCost (w : Walk n f c s) (h : turn 0 < s 0) (j) (hj : j+1 ≤ n) :
    shifted (j+1) ≤ s (j+1) := by
  have a := w.five (by omega) h
  induction j using Nat.strong_induction_on with
  | h j ih =>
    match j with
    | 0 => exact a
    | 1 =>
      have q := Forces.tripleStrong w.blank (w.positive 0 (by omega)) (w.positive 1 (by omega))
        (w.positive 2 hj) (w.inc 0 (by omega)) (w.inc 1 hj) (w.change 0 (by omega))
        (w.change 1 hj) (w.forced 0 (by omega)) (w.forced 1 (by omega)) (w.forced 2 hj)
      have b : s 0+s 1+3 ≤ s 2 := q.1
      have c : s 0=2 → s 0+s 1+4 ≤ s 2 := q.2 1
      change 1 < s 0 at h
      change 11 ≤ s 2
      omega
    | j+2 =>
      have x := ih j (by omega) (by omega)
      have y := ih (j+1) (by omega) (by omega)
      have u : s (j+1)+s (j+1+1)+3 ≤ s (j+2+1) := w.step (j+1) hj
      have v : shifted (j+2+1) = shifted (j+1)+shifted (j+1+1)+3 := shiftedRec (j+1)
      omega

def seed (i : ℕ) := if i=1 ∨ i=3 then 1 else if i=0 then 0 else 2

theorem firstSharp : ∃ g, ∀ j, Walk j g hue shifted := by
  have l : Walk 1 seed hue shifted := by
    refine ⟨rfl,by decide,fun j _ => huePos j,?_,fun j _ => hueDiff j,?_⟩
    · intro i h
      rw [show i=0 by omega]
      decide
    · intro i h
      rcases (show i=0 ∨ i=1 by omega) with rfl | rfl
      · change Forces 2 seed 1 3
        apply ofPairs (by decide)
        intro u v e
        dsimp [seed]
        split_ifs <;> omega
      · change Forces 2 seed 2 5
        apply ofPairs (by decide)
        intro u v e
        dsimp [seed]
        split_ifs <;> omega
  apply lasting (d:=0) (m:=0) l
  intro i _
  cases i with
  | zero => decide
  | succ i =>
    change shifted (i+2) = shifted (i+1)+(shifted i+3)+0
    rw [shiftedRec]
    omega

theorem firstThreshold (j M : ℕ) :
    (∃ f c s, Walk (j+1) f c s ∧ turn 0 < s 0 ∧ s (j+1) ≤ M)
     ↔ turn (j+1)+2*fib (j+2) ≤ M := by
  constructor
  · rintro ⟨_,_,_,w,h,u⟩
    exact (w.firstCost h j le_rfl).trans u
  · intro m
    obtain ⟨g,h⟩ := firstSharp
    exact ⟨g,hue,shifted,h _,by decide,m⟩

#print axioms firstThreshold
end SumDial
