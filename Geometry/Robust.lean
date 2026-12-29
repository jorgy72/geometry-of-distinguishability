import Std

/-!
Worst-case binary discrimination of a reference from many alternatives.

Each probe has been normalized to give zero on the reference. A one
costs the reference one lie. Alternative w is still possible for h w > 0
and has h w - 1 lies left. An erasure is reported and charged to a
common budget. Repetitions are allowed. Both games have an upper bound
on the number of rounds. No finiteness assumption on W or P is needed.
-/
namespace Robust

variable {W P : Type} (T : P → W → Bool)

def hit (p : P) (w : W) : Nat := if T p w then 1 else 0

def hits (w : W) : List P → Nat
  | [] => 0
  | p :: ps => hit T p w + hits w ps

def Clear (h : W → Nat) := ∀ w, h w = 0

def Covers (h : W → Nat) (ps : List P) := ∀ w, h w ≤ hits T w ps

def zero (h : W → Nat) (p : P) (w : W) := h w - hit T p w
def one (h : W → Nat) (p : P) (w : W) := h w - (1 - hit T p w)

/-- Adaptive play. A branch inconsistent with the reference is already won.
    Otherwise an answer is final exactly when all alternatives are gone. -/
inductive Wins : (W → Nat) → Nat → Nat → Nat → Prop
  | done {h b e n} : Clear h → Wins h b e n
  | query {h b e n} (p : P)
      (z : Wins (zero T h p) b e n)
      (o : ∀ k, b = k + 1 → Wins (one T h p) k e n)
      (a : ∀ k, e = k + 1 → Wins h b k n) :
      Wins h b e (n + 1)

def Bound (h : W → Nat) (b e n : Nat) :=
  Clear h ∨ ∃ ps : List P, Covers T h ps ∧ ps.length + b + e ≤ n

theorem necessary {h b e n} (win : Wins T h b e n) :
    Bound T h b e n := by
  induction win with
  | done cl => exact Or.inl cl
  | @query h b e n p _ _ _ iz io ia =>
    by_cases cl : Clear h
    · exact Or.inl cl
    right
    rcases iz with z | ⟨ps,hs,le⟩
    · have small : ∀ w, h w ≤ hit T p w := fun w => Nat.sub_eq_zero_iff_le.mp (z w)
      refine ⟨[p], ?_, ?_⟩
      · intro w
        simpa [hits] using small w
      · simp only [List.length_singleton]
        cases b with
        | zero =>
          cases e with
          | zero => omega
          | succ j =>
            rcases ia j rfl with ce | ⟨ps,hp,hj⟩
            · exact (cl ce).elim
            · have pos : ps.length ≠ 0 := by
                intro hn
                apply cl
                intro w
                have := hp w
                simp [List.length_eq_zero_iff.mp hn, hits] at this
                exact this
              omega
        | succ j =>
          have same : ∀ w, one T h p w = h w := by
            intro w
            have hw := small w
            unfold one
            unfold hit at *
            cases eq : T p w <;> simp [eq] at hw ⊢ <;> omega
          rcases io j rfl with co | ⟨ps,hp,hj⟩
          · exact (cl (fun w => (same w).symm.trans (co w))).elim
          · have pos : ps.length ≠ 0 := by
              intro hn
              apply cl
              intro w
              have := hp w
              simpa [List.length_eq_zero_iff.mp hn, hits, same] using this
            omega
    · refine ⟨p::ps, ?_, by simp; omega⟩
      intro w
      have hw := hs w
      unfold zero at hw
      simp only [hits]
      omega


theorem sufficient {h b e n} (cond : Bound T h b e n) :
    Wins T h b e n := by
  induction n generalizing h b e with
  | zero =>
    apply Wins.done
    rcases cond with cl | ⟨ps,hp,hle⟩
    · exact cl
    intro w
    have := hp w
    have hn : ps.length = 0 := by omega
    simpa [List.length_eq_zero_iff.mp hn,hits] using this
  | succ n ih =>
    rcases cond with cl | ⟨ps,hp,hle⟩
    · exact Wins.done cl
    cases ps with
    | nil =>
      apply Wins.done
      intro w
      simpa [hits] using hp w
    | cons p ps =>
      simp only [List.length_cons] at hle
      apply Wins.query p
      · apply ih
        refine Or.inr ⟨ps,?_,by omega⟩
        intro w
        have := hp w
        simp only [hits] at this
        unfold zero
        omega
      · intro j hj
        apply ih
        refine Or.inr ⟨p::ps,?_,by simp only [List.length_cons]; omega⟩
        intro w
        exact Nat.le_trans (Nat.sub_le _ _) (hp w)
      · intro j hj
        apply ih
        exact Or.inr ⟨p::ps,hp,by simp only [List.length_cons]; omega⟩


theorem adaptive {h b e n} : Wins T h b e n ↔ Bound T h b e n :=
  ⟨necessary T, sufficient T⟩


/-- A fixed list is ambiguous if a single transcript can still be generated
    by the reference and a particular alternative. Here a and b are the
    actual remaining numbers of lies of that alternative and reference. -/
def Ambiguous (w : W) : List P → Nat → Nat → Nat → Prop
  | [], _, _, _ => True
  | p::ps, a, b, e =>
      ((hit T p w ≤ a ∧ Ambiguous w ps (a - hit T p w) b e) ∨
       (1 ≤ b ∧ 1 - hit T p w ≤ a ∧ Ambiguous w ps (a - (1 - hit T p w)) (b - 1) e) ∨
       (1 ≤ e ∧ Ambiguous w ps a b (e-1)))

theorem ambiguity_iff (w : W) (ps : List P) (a b e : Nat) :
    Ambiguous T w ps a b e ↔ hits T w ps ≤ a + b + e := by
  induction ps generalizing a b e with
  | nil => simp [Ambiguous,hits]
  | cons p ps ih =>
    simp only [Ambiguous,ih,hits]
    by_cases ht : T p w = true
    · simp [hit,ht]
      omega
    · simp [hit,ht]
      omega

theorem fixed (ps : List P) (a : W → Nat) (b e : Nat) :
    (∀ w, ¬ Ambiguous T w ps (a w) b e) ↔
      Covers T (fun w => a w + b + e + 1) ps := by
  simp only [Covers,ambiguity_iff]
  exact forall_congr' (fun w => by omega)

theorem live_adaptive [Nonempty W] (a : W → Nat) (b e n : Nat) :
    Wins T (fun w => a w + 1) b e n ↔
    ∃ ps, Covers T (fun w => a w + 1) ps ∧ ps.length + b + e ≤ n := by
  rw [adaptive]
  unfold Bound
  have nc : ¬ Clear (fun w => a w + 1) := by
    intro h
    obtain ⟨w⟩ := ‹Nonempty W›
    exact Nat.succ_ne_zero _ (h w)
  simp [nc]

#print axioms adaptive
#print axioms fixed
#print axioms live_adaptive
end Robust
