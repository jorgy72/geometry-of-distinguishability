import Geometry.Rise
namespace SumDial
variable {n : ℕ} {f c s r : ℕ → ℕ}

theorem gapCost (i : ℕ) : turn i + 2*gap (i+1) ≤ turn (i+1) := by
  match i with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | i+3 =>
    have a := turnRec i
    have b : turn (i+4) = turn (i+2) + turn (i+3) + 3 := turnRec (i+2)
    have u := Alternating.inc i
    have d : gap (i+4) = turn i+3 := gap.eq_5 i
    change turn (i+3) + 2*gap (i+4) ≤ turn (i+4)
    omega

theorem gapBig (i : ℕ) : 3*gap (i+1) ≤ turn i + 3 := by
  match i with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | i+3 =>
    have a := turnRec i
    have b : turn (i+3) = turn (i+1) + turn (i+2) + 3 := turnRec (i+1)
    have u := Alternating.inc i
    have d : gap (i+4) = turn i+3 := gap.eq_5 i
    change 3*gap (i+4) ≤ turn (i+3)+3
    omega

theorem sameStep (w : Walk n f c s) (z : Walk n f c r) (i) (hi : i < n)
    (tight : s i = turn i)
    (ge : ∀ j ≤ n, s j ≤ r j)
    (cl : Closed n f c r) (endp : r n < turn (n+1)) :
    baseStep r i = baseStep turn i := by
  cases i with
  | zero => rfl
  | succ i =>
    have each (t : ℕ) (ht : t < n) : r t < s (t+1) := by
      induction t with
      | zero =>
        exact z.upperEdge cl endp 0 ht.le (w.positive 1 ht) (w.forced 1 ht)
          (fun _ h => by omega) (w.change 0 ht).symm
      | succ t ih =>
        apply z.upperEdge cl endp (t+1) ht.le (w.positive (t+2) ht)
          (w.forced (t+2) ht) _ (w.change (t+1) ht).symm
        intro j e
        rw [show j=t by omega]
        exact (ih (by omega)).trans (w.inc (t+1) ht)
    have l := each i (by omega)
    have a := w.between i (by omega) tight (z.positive i (by omega))
      (z.forced i (by omega)) l
    have b := ge i (by omega)
    have d := w.prev i (by omega) tight
    change r i + 3 = turn i + 3
    omega

theorem startCost (w : Walk n f c s) (z : Walk n f c r) (i) (hi : i < n)
    (tight : s i = turn i) (large : turn (i+1) < s (i+1))
    (ge : ∀ j ≤ n, s j ≤ r j) (step : baseStep r i = baseStep turn i) :
    (gap (i+1) ≤ rise r i ∧
      over r (i+1) = over r i + rise r i) ∨
    (2*gap (i+1) ≤ over r i ∧ 2*gap (i+1) ≤ over r (i+1)) := by
  have u := ge i hi.le
  have v := ge (i+1) hi
  have b := z.balance i hi
  have a := turnStep i
  have gt := Alternating.inc i
  have ne := z.change i hi
  have h := z.inc i hi
  have t := w.project i hi.le tight (w.forced i hi.le) (z.forced i hi.le)
      (z.forced (i+1) hi) ne (by omega) h (turn (i+1)+rise r i) (by omega) (by omega)
  unfold over
  by_cases e : gap (i+1) ≤ rise r i
  · exact .inl ⟨e,by omega⟩
  right
  have p := gapCost i
  by_contra bad
  have q := w.project i hi.le tight (z.forced i hi.le) (z.forced i hi.le)
      (z.forced (i+1) hi) ne h h (turn (i+1)-(r i-turn i)) (by omega) (by omega)
  omega
end SumDial
