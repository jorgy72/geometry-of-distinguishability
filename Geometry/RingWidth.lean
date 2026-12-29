import Geometry.IntervalMenu
/-! A fixed recurrent tanh network of every width d ≥ 2 realizes every
union of d intervals. All targets use the same length. One common decoder
preserves real-valued menu budgets. -/
namespace Mirror
noncomputable section
variable {d : ℕ}

/-- The actual network is given by pairCue, signal, history, logit.
Both the edit location and overwritten value are shared between copies.
The readout is a sum. Its cyclic permutation on the last step is immaterial.
The tag is an independent constant 1; thresholds are below 1. -/
theorem universal (d : ℕ) (h : 2 ≤ d) :
    ∃ q : ℕ, (q:ℝ) ≤ 18*10^14 ∧ 0 < weight d q ∧
      ∀ n l : ℕ, 1 ≤ n → n*d ≤ 2^l →
      0 < eta d n ∧ 0 < margin d q n ∧ margin d q n ≤ 1/100 ∧
      ∃ (E : Fin n → ℝ) (F : ℝ → Fin n) (w : Row d n → List Bool),
        Sheet d q n l E F w ∧
        (∀ i j, i < j → E j+4*eta d n ≤ E i) ∧
        ∀ z, guard d q n z →
          (∀ R j x, |x-E j| ≤ eta d n/4 →
            (response d q (w R) x z ↔ member R j) ∧
            (directedWrite d q (w R) x z ↔ member R j)) ∧
          ∀ P k, (solves detect q w P z k ↔ cover P k) ∧
            (solves correct q w P z k ↔ cover P k) := by
  obtain ⟨q,p,a⟩ := tune h
  refine ⟨q,a.integer,a.weight0.1,?_⟩
  intro n l b e
  obtain ⟨E,j⟩ := Classical.axiomOfChoice (a.setting b)
  obtain ⟨F,k⟩ := nearest b d
  obtain ⟨w,r⟩ := Classical.axiomOfChoice (a.fits b e)
  have s : Sheet d q n l E F w :=
    ⟨j,fun R => (r R).1,fun R _ t => a.denied b (r R).2 t,
      fun R _ t i => a.direct b (r R).2 t (j i).2,
      fun R _ t _ m _ v => a.encodes b (r R).2 t m v,
      fun R _ t x g => a.decoded b (r R).2 t (k x) g⟩
  exact ⟨(a.positive b).1,(a.margin b).1,(a.margin b).2,E,F,w,s,
    fun _ _ t => a.decreasing b (fun i => (j i).2) t,
    fun _ t => ⟨fun R i _ v => a.around b (r R).2 t (j i).2 v,s.budgets t⟩⟩

#print axioms universal
end
end Mirror
