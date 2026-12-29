import Geometry.Runs
namespace SumDial
variable {n : ℕ} {f c r : ℕ → ℕ}

private def put (a : ℕ → ℕ) (i t j : ℕ) := if j < i then a j else if j=i then t else a (j-1)

private theorem forward (w : Walk n f c r) (j) (lj : j ≤ n) : 0 < r j := by
  induction j with
  | zero => exact w.nonzero
  | succ i ih => exact (ih (by omega)).trans (w.inc i lj)

theorem Walk.insert (w : Walk n f c r) (i : ℕ) (hi : i ≤ n)
    {d p} (dp : 0 < d) (q : Forces 2 f d p)
    (lo : ∀ j, i=j+1 → r j < p ∧ c j ≠ d)
    (lt : p < r i) (neq : d ≠ c i) : turn (n+1) ≤ r n := by
  have pos : 0 < p := by
    by_contra bad
    rw [show p=0 by omega] at q
    have z := q.self (by omega)
    rw [w.blank] at z
    omega
  have path : Walk (n+1) f (put c i d) (put r i p) := by
    refine ⟨w.blank,?_,?_,?_,?_,?_⟩
    · dsimp [put]
      have := w.nonzero
      split
      · omega
      · split <;> omega
    · intro j l
      dsimp [put]
      split
      · exact w.positive j (by omega)
      · split
        · exact dp
        · exact w.positive (j-1) (by omega)
    · intro j hj
      by_cases a : j+1 < i
      · have b : j < i := by omega
        simpa [put,a,b] using w.inc j (by omega)
      by_cases b : j+1=i
      · have z : j < i := by omega
        have v := (lo j b.symm).1
        simpa [put,z,show ¬j+1<i by omega,b] using v
      by_cases z : j=i
      · subst j
        simpa [put,show ¬i+1<i by omega,show i+1≠i by omega] using lt
      · have m : i<j := by omega
        have u := w.inc (j-1) (by omega)
        rw [Nat.sub_add_cancel (show 1 ≤ j by omega)] at u
        simpa [put,m.le,show ¬j<i by omega,a,b,z] using u
    · intro j hj
      by_cases a : j+1 < i
      · have b : j < i := by omega
        simpa [put,a,b] using w.change j (by omega)
      by_cases b : j+1=i
      · have z : j < i := by omega
        have v := (lo j b.symm).2
        simpa [put,z,show ¬j+1<i by omega,b] using v
      by_cases z : j=i
      · subst j
        simpa [put,show ¬i+1<i by omega,show i+1≠i by omega] using neq
      · have m : i<j := by omega
        have u := w.change (j-1) (by omega)
        rw [Nat.sub_add_cancel (show 1 ≤ j by omega)] at u
        simpa [put,m.le,show ¬j<i by omega,a,b,z] using u
    · intro j hj
      dsimp [put]
      split
      · exact w.forced j (by omega)
      · split
        · exact q
        · exact w.forced (j-1) (by omega)
  have := path.bound (n+1) le_rfl
  simpa [put,show ¬n+1 < i by omega,show n+1 ≠ i by omega] using this

theorem Walk.upperEdge (w : Walk n f c r) (cl : Closed n f c r) (endp : r n < turn (n+1))
    (i) (hi : i ≤ n) {d p} (dp : 0 < d) (q : Forces 2 f d p)
    (lo : ∀ j, i=j+1 → r j < p) (neq : d ≠ c i) : r i < p := by
  by_contra bad
  have ne := q.different (w.forced i hi) neq
  apply not_le.mpr endp
  apply w.insert i hi dp q _ (by omega) neq
  intro j hj
  refine ⟨lo j hj,?_⟩
  intro e
  rw [← e] at q
  subst i
  have := cl j hi p (by omega) q
  exact not_le.mpr (lo j rfl) this
end SumDial
