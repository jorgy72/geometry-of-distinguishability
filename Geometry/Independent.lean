import Geometry.Signal
/-! Independent control of all two-cue contributions to the final readout.
The parameters q and d suffice for the physical network. -/
namespace Mirror
noncomputable section
variable {d q : ℕ} {p : ℝ}

theorem Tune.fill (a : Tune d q p) (X Y : Fin d → ℝ)
    (x : ∀ i, |X i-gap d q| ≤ size d) (y : ∀ i, |Y i-gap d q| ≤ size d)
    (m : ℕ) :
    ∃ l : List Bool, l.length = d*(m+1) ∧
      ∀ i : Fin d, near (accuracy m) (naturalPair d l i) (X i,Y i) := by
  have g (i : Fin d) := a.word (n:=(i:ℕ)+2) (by omega) (x i) (y i) m
  obtain ⟨L,e⟩ := Classical.axiomOfChoice g
  obtain ⟨l,z,k,b,h⟩ := a.interleave (m:=m) L (fun i => (e i).1)
  refine ⟨l,k,?_⟩
  intro i
  rw [a.output,h i,deliver_it]
  exact (e i).2 (z i) (b i)

theorem independent (d : ℕ) (k : 2 ≤ d) :
    ∃ q : ℕ, (q:ℝ) ≤ 18*10^14 ∧ 0 < size d ∧ size d ≤ gap d q ∧
      ∀ X Y : Fin d → ℝ, (∀ i, |X i-gap d q| ≤ size d) →
        (∀ i, |Y i-gap d q| ≤ size d) → ∀ m : ℕ,
          ∃ l : List Bool, l.length = d*(m+1) ∧
            ∀ i : Fin d, near (accuracy m) (naturalPair d l i) (X i,Y i) := by
  obtain ⟨q,p,a⟩ := tune k
  exact ⟨q,a.integer,a.square.dp,a.square.height.1,a.fill⟩

#print axioms independent
end
end Mirror
