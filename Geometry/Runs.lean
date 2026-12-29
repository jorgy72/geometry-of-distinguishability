import Geometry.Extension
namespace SumDial

variable {n : ℕ} {f c s r : ℕ → ℕ}

theorem Forces.mixed {p q a b y t : ℕ}
    (u : Forces 2 f a p) (v : Forces 2 f a q) (w : Forces 2 f b y)
    (blank : f 0 ≠ a) (ab : a ≠ b) (one : p < y) (two : q < y) (eq : t+y=p+q) :
    Forces 2 f a t := by
  apply ofPairs blank
  intro x z xz
  by_contra bad
  have i := u.pair x (p-x) (by omega) fun h => bad (.inl h)
  have j := v.pair z (q-z) (by omega) fun h => bad (.inr h)
  have l := w.pair (p-x) (q-z) (by omega) (by omega)
  omega

def Closed (n : ℕ) (f c r : ℕ → ℕ) :=
  ∀ j < n, ∀ p < r (j+1), Forces 2 f (c j) p → p ≤ r j

private theorem maximum (P : ℕ → Prop) (n t) (lt : t < n) (p : P t) :
    ∃ a < n, P a ∧ ∀ x < n, P x → x ≤ a := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : P n
    · exact ⟨n,by omega,e,fun x h _ => by omega⟩
    have v : n ≠ t := by rintro rfl; contradiction
    obtain ⟨a,l,q,b⟩ := ih (by omega)
    refine ⟨a,by omega,q,?_⟩
    intro x u r
    have : n ≠ x := by rintro rfl; contradiction
    exact b x (by omega) r

theorem Walk.close (w : Walk n f c s) :
    ∃ r, Walk n f c r ∧ r n=s n ∧ (∀ j ≤ n, s j ≤ r j) ∧ Closed n f c r := by
  induction n generalizing s with
  | zero => exact ⟨s,w,rfl,fun _ _ => le_rfl,fun j l => by omega⟩
  | succ n ih =>
    obtain ⟨a,lt,h,p⟩ := maximum (Forces 2 f (c n)) (s (n+1)) (s n)
      (w.inc n (by omega)) (w.forced n (by omega))
    have m := p _ (w.inc n (by omega)) (w.forced n (by omega))
    let t := fun j => if j=n then a else s j
    have ge (j) : s j ≤ t j := by
      dsimp [t]
      split
      · subst j;exact m
      · exact le_rfl
    have v : Walk n f c t := by
      refine ⟨w.blank,lt_of_lt_of_le w.nonzero (ge 0),fun j x => w.positive j (by omega),
         ?_,fun j x => w.change j (by omega),?_⟩
      · intro j hj
        apply lt_of_lt_of_le _ (ge (j+1))
        rw [show t j = s j by simp [t,hj.ne]]
        exact w.inc _ (by omega)
      · intro j hj
        dsimp [t]
        split
        · subst j; exact h
        · exact w.forced j (by omega)
    obtain ⟨u,z,e,g,d⟩ := ih v
    have en : u n = a := by simpa [t] using e
    let r := fun j => if j≤n then u j else s j
    have small (j) (hj : j ≤ n) : r j = u j := if_pos hj
    have high : r (n+1) = s (n+1) := if_neg (by omega)
    refine ⟨r, ?_, high,?_,?_⟩
    · refine ⟨w.blank,by rw [small 0 (by omega)];exact z.nonzero,w.positive,
         ?_,w.change,?_⟩
      · intro j hj
        rw [small j (by omega)]
        by_cases jn : j=n
        · subst j; rw [high,en]; exact lt
        · rw [small (j+1) (by omega)]; exact z.inc j (by omega)
      · intro j hj
        by_cases l : j≤n
        · rw [small j l];exact z.forced j l
        · dsimp [r];rw [if_neg l];exact w.forced j hj
    · intro j hj
      by_cases l : j≤n
      · rw [small j l];exact (ge j).trans (g j l)
      · exact (show s j = r j from (if_neg l).symm).le
    · intro j hj x l fz
      by_cases jn : j=n
      · subst j; rw [high] at l;rw [small n le_rfl,en];exact p x l fz
      · rw [small (j+1) (by omega)] at l
        rw [small j (by omega)]
        exact d j (by omega) x l fz
end SumDial
