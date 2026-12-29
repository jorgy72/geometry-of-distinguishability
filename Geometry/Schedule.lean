import Geometry.Stream

/-! A sharp witness for every positive first-delay index.
Index zero is treated separately. -/
namespace SumDial
open Alternating
def delayed (i j : ℕ) := turn j + price (gap (i+1)) (j-i)

theorem delayedAt (i k : ℕ) : delayed i (i+k) = turn (i+k) + price (gap (i+1)) k := by
  simp [delayed]

theorem delayedStart (i j : ℕ) (h : j ≤ i) : delayed i j = turn j := by
  simp [delayed,Nat.sub_eq_zero_of_le h,price]

theorem delayedStep (i : ℕ) : March (delayed i) i (gap (i+1)) := by
  intro j h
  by_cases e : i=j
  · subst j
    have a : baseStep (delayed i) i = baseStep turn i := by
      cases i with
      | zero => rfl
      | succ i =>
        rw [baseStep,baseStep,delayedStart (i+1) i (by omega)]
    rw [delayedAt i 1,delayedStart i i le_rfl,a,price.eq_2,turnStep]
  obtain ⟨k,rfl⟩ : ∃ k, j=i+k+1 := ⟨j-i-1,by omega⟩
  change delayed i (i+(k+2)) = delayed i (i+(k+1)) + (delayed i (i+k)+3) + gap (i+1)
  rw [delayedAt i (k+2),delayedAt i (k+1),delayedAt i k,priceRec,
      ← Nat.add_assoc i k 2,← Nat.add_assoc i k 1,turnRec]
  omega

theorem delayedInitial (i) : Walk (i+1)
    (extended i) hue (delayed i) := by
  have w := extend i _ ((inc i).trans_le (Nat.le_add_right _ _)) (allowSecond i)
  have e (j) (h : j ≤ i+1) :
      delayed i j = finish i (turn (i+1)+gap (i+1)) j := by
    by_cases p : j ≤ i
    · rw [delayedStart i j p,finish,if_pos p]
    · rw [show j=i+1 by omega,delayedAt i 1,price.eq_2,finish,if_neg (by omega)]
  refine ⟨w.blank,by rw [e 0 (by omega)];exact w.nonzero,w.positive,?_,w.change,?_⟩
  · intro j hj
    rw [e j hj.le,e (j+1) hj]
    exact w.inc _ hj
  · intro j hj
    rw [e j hj]
    exact w.forced _ hj

theorem forever (i : ℕ) :
    ∃ g, ∀ j, Walk j g hue (delayed i) :=
  lasting (delayedInitial i) (delayedStep i)

theorem sharpDelay (i k : ℕ) :
    ∃ f s, Walk (i+k+1) f hue s ∧
       (∀ j ≤ i, s j = turn j) ∧ turn (i+1) < s (i+1) ∧
       s (i+k+1) = turn (i+k+1)+price (gap (i+1)) (k+1) := by
  obtain ⟨f,h⟩ := forever i
  refine ⟨f,delayed i,h _,delayedStart i,?_,delayedAt i (k+1)⟩
  have := gapPositive (i+1)
  rw [delayedAt i 1,price.eq_2]
  omega

theorem delayThreshold (i k M : ℕ) :
    (∃ f c s, Walk (i+k+1) f c s ∧ s i = turn i ∧ turn (i+1) < s (i+1) ∧ s (i+k+1) ≤ M)
    ↔ turn (i+k+1) + price (gap (i+1)) (k+1) ≤ M := by
  constructor
  · rintro ⟨f,c,s,w,u,v,p⟩
    exact (w.delay i k rfl u v).trans p
  · intro h
    obtain ⟨f,s,w,u,v,p⟩ := sharpDelay i k
    exact ⟨_,_,_,w,u _ le_rfl,v,p.trans_le h⟩

#print axioms forever
#print axioms delayThreshold
end SumDial
