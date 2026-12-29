import Geometry.Reflections
namespace SumDial
variable {n : ℕ} {f col s : ℕ → ℕ}

theorem Walk.between (w : Walk n f col s) (i) (hi : i < n)
    (eq : s (i+1) = turn (i+1)) {t d} (pd : 0 < d) (hd : Forces 2 f d t)
    (lt : t < s (i+1)) : t ≤ s i := by
  have p := w.prev i hi eq
  by_contra gt
  cases i with
  | zero =>
    change s 1 = 3 at eq
    change s 0 = 1 at p
    change t < s 1 at lt
    by_cases e : col 0 = d
    · have ne : d ≠ col 1 := by rw [← e]; exact w.change 0 hi
      have q := Forces.pairGap w.blank pd (w.positive 1 hi) lt ne hd (w.forced 1 hi)
      omega
    · have q := Forces.pairGap w.blank (w.positive 0 (by omega)) pd (not_le.mp gt) e
        (w.forced 0 (by omega)) hd
      omega
  | succ i =>
    have q := w.prev i (by omega) p
    exact Forces.noMiddle w.blank (w.positive i (by omega)) (w.positive (i+1) (by omega))
      (w.positive (i+2) hi) (w.change i (by omega)) (w.change (i+1) hi)
      (w.inc i (by omega)) (by rw [q,p,eq,turnRec]) (w.forced i (by omega))
      (w.forced (i+1) (by omega)) (w.forced (i+2) hi) pd hd (not_le.mp gt) lt

theorem twiceGap (i : ℕ) : gap (i+4) ≤ 2*gap (i+3) := by
  cases i with
  | zero => decide
  | succ i =>
    change gap (i+1+4) ≤ 2*gap (i+4)
    rw [gap.eq_5 (i+1),gap.eq_5 i]
    have := turnBound i
    omega

def Near (s : ℕ → ℕ) (i : ℕ) : Prop := s i = turn i ∨ turn i + gap i ≤ s i

private theorem fourth (w : Walk n f col s) (hn : 3 ≤ n) : Near s 3 := by
  have x := w.bound 1 (by omega)
  have y := w.bound 2 (by omega)
  change 3 ≤ s 1 at x
  change 7 ≤ s 2 at y
  change s 3 = 13 ∨ 13+2 ≤ s 3
  have m : s 1+s 2+3 ≤ s 3 := w.step 1 hn
  by_contra bad
  have p := w.positive 2 (by omega)
  have b : f 0 ≠ col 2 := by rw [w.blank];omega
  let h := 2*s 2 - s 3
  have r := (w.forced 2 (by omega)).reflectBack (w.forced 3 hn) b
    (w.change 2 hn) (w.inc 2 hn) (t:=h) (by dsimp [h]; omega)
  have u : h ≠ 0 := by rintro e; rw [e] at r; exact b (r.self (by omega))
  have q := Forces.pairGap w.blank p (w.positive 1 (by omega))
    (show h < s 1 by dsimp [h]; omega) (w.change 1 (by omega)).symm r
    (w.forced 1 (by omega))
  dsimp [h] at *
  omega

set_option maxHeartbeats 1000000 in
private theorem terminal (w : Walk n f col s) (i : ℕ) (hn : i+4 ≤ n)
    (ex : s (i+2) = turn (i+2)) (ey : Near s (i+3)) : Near s (i+4) := by
  have ec : s (i+1) = turn (i+1) := w.prev (i+1) (by omega) ex
  have eb := w.prev i (by omega) ec
  have q := turnRec i
  have r : turn (i+3) = turn (i+1) + turn (i+2) + 3 := turnRec (i+1)
  have l : turn (i+4) = turn (i+2) + turn (i+3) + 3 := turnRec (i+2)
  have g : gap (i+4) = turn i + 3 := gap.eq_5 i
  have m : s (i+2)+s (i+3)+3 ≤ s (i+4) := w.step (i+2) hn
  have u := w.bound (i+3) (by omega)
  have b := w.positive (i+3) (by omega)
  have nb : f 0 ≠ col (i+3) := by rw [w.blank];omega
  have xt : s i < s (i+1) := w.inc i (by omega)
  have gap2 := twiceGap i
  have cb : s i + 2 ≤ s (i+1) := Forces.pairGap w.blank (w.positive _ (by omega))
    (w.positive _ (by omega)) xt (w.change i (by omega)) (w.forced i (by omega))
    (w.forced (i+1) (by omega))
  unfold Near at *
  by_contra bad
  obtain ⟨h,he⟩ : ∃ h, h+s (i+4)=2*s (i+3) := by
    exact ⟨2*s (i+3)-s (i+4), by omega⟩
  have hh := (w.forced (i+3) (by omega)).reflectBack (w.forced (i+4) hn) nb
    (w.change (i+3) hn) (w.inc (i+3) hn) he
  have hp : h ≠ 0 := by rintro e; rw [e] at hh; exact nb (hh.self (by omega))
  have hc : h ≤ s (i+1) := w.between (i+1) (by omega) ex b hh
    (show h < s (i+2) by omega)
  have yy : s (i+3) = turn (i+3) := by omega
  have hx := w.positive (i+2) (by omega)
  have fb := (w.forced (i+2) (by omega)).reflectBack (w.forced (i+3) (by omega))
    (by rw [w.blank];omega) (w.change (i+2) (by omega)) (w.inc (i+2) (by omega))
    (t:=s i) (by omega)
  have diff : col (i+3) ≠ col (i+2) := (w.change (i+2) (by omega)).symm
  have eqb : col i = col (i+2) :=
    ((w.forced i (by omega)).self (by omega)).symm.trans (fb.self (by omega))
  have hle := w.between i (by omega) ec b hh (by omega)
  have ne := hh.different fb diff
  have endp := Forces.tripleGap w.blank b (w.positive i (by omega)) (w.positive (i+1) (by omega))
    (show h < s i by omega) xt (by rwa [eqb]) (w.change i (by omega)) hh
    (w.forced i (by omega)) (w.forced (i+1) (by omega))
  omega

private theorem fifth (w : Walk n f col s) (hn : 4 ≤ n) : Near s 4 := by
  have uy := fourth w (by omega)
  by_cases e : s 2 = turn 2
  · exact terminal w 0 hn e uy
  have p := w.bound 2 (by omega)
  change 7 ≤ s 2 at p
  change s 2 ≠ 7 at e
  have m : s 2-7 ≤ s 3-13 := w.monotone 2 (by omega)
  change s 3 = 13 ∨ 13+2 ≤ s 3 at uy
  have q := Forces.tripleStrong w.blank (w.positive 2 (by omega)) (w.positive 3 (by omega))
    (w.positive 4 hn) (w.inc 2 (by omega)) (w.inc 3 hn) (w.change 2 (by omega))
    (w.change 3 hn) (w.forced 2 (by omega)) (w.forced 3 (by omega)) (w.forced 4 hn)
  have h : s 2+s 3+3 ≤ s 4 := q.1
  have j : s 2=8 → s 2+s 3+4 ≤ s 4 := q.2 4
  change s 4 = 23 ∨ 23+4 ≤ s 4
  omega

theorem Walk.second (w : Walk n f col s) (i : ℕ) (hi : i ≤ n) :
    s i = turn i ∨ turn i + gap i ≤ s i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have h := w.bound i hi
    match i with
    | 0 => rw [gap];omega
    | 1 => rw [gap];omega
    | 2 => rw [gap];omega
    | 3 => exact fourth w hi
    | 4 => exact fifth w hi
    | i+5 =>
      have ey := ih (i+4) (by omega) (by omega)
      rcases ih (i+3) (by omega) (by omega) with ex|ex
      · exact terminal w (i+1) hi ex ey
      · have r : turn (i+5) = turn (i+3) + turn (i+4) + 3 := turnRec (i+3)
        have m : s (i+3)+s (i+4)+3 ≤ s (i+5) := w.step (i+3) hi
        have d : s (i+3)-turn (i+3) ≤ s (i+4)-turn (i+4) := w.monotone (i+3) (by omega)
        have p : 0 < gap (i+3) := by
          cases i with
          | zero => decide
          | succ i => change 0 < gap (i+4); rw [gap.eq_5];omega
        have := gapRec i
        omega

#print axioms Walk.second
end SumDial
