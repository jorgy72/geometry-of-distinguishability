import Geometry.Accumulate
namespace SumDial
open Alternating

/-- Reassign only positions beyond x. A pair at y with one
of the old positions already of color a allows a free choice. -/
def attach (f : ℕ → ℕ) (a b x y u : ℕ) :=
  if u ≤ x then f u else if y < u ∨ (y-u ≤ x ∧ f (y-u) = a) then b else a

variable {f c s : ℕ → ℕ} {n a b x y z : ℕ}

theorem Forces.keep (w : Forces 2 f a y) (nil : f 0 ≠ a) :
    Forces 2 (attach f a b x y) a y := by
  apply ofPairs (by simpa [attach] using nil)
  intro u v e
  by_cases p : u ≤ x
  · rw [show attach f a b x y u = f u by simp [attach,p]]
    by_cases q : v ≤ x
    · rw [show attach f a b x y v = f v by simp [attach,q]]
      exact or_iff_not_imp_left.mpr (w.pair u v e)
    · by_cases hu : f u = a
      · exact .inl hu
      · right
        have l : y-v=u := by omega
        simp [attach,q,l,hu,show ¬y<v by omega]
  · by_cases h : y-u ≤ x ∧ f (y-u)=a
    · right
      have l : v=y-u := by omega
      rw [l]
      simp [attach,h.1,h.2]
    · left
      simp only [attach,if_neg p,if_neg (show ¬(y<u ∨ y-u≤x ∧ f (y-u)=a) by omega)]

theorem reaches (xy : x < y) (nil : f 0 ≠ b) (lt : x+y < z)
    (back : 2*y < z ∨ ∃ h, h ≤ x ∧ h+z=2*y ∧ Forces 2 f a h) :
    Forces 2 (attach f a b x y) b z := by
  apply ofPairs (by simpa [attach] using nil)
  intro u v e
  by_cases p : y < u
  · exact .inl (by simp [attach,p,show ¬u ≤ x by omega])
  by_cases q : y < v
  · exact .inr (by simp [attach,q,show ¬v ≤ x by omega])
  rcases back with h|⟨h,hx,s,w⟩
  · omega
  have r : y-u + (y-v)=h := by omega
  by_cases a1 : f (y-u)=a
  · left
    simp [attach,show ¬u≤x by omega,show y-u≤x by omega,a1]
  · right
    have a2 := w.pair (y-u) (y-v) r a1
    simp [attach,show ¬v≤x by omega,show y-v≤x by omega,a2]

theorem Walk.grow (w : Walk (n+1) f c s)
    (pos : 0 < c (n+2)) (ne : c (n+1) ≠ c (n+2))
    (lt : s n+s (n+1) < s (n+2))
    (back : 2*s (n+1) < s (n+2) ∨
      ∃ h, h ≤ s n ∧ h+s (n+2)=2*s (n+1) ∧ Forces 2 f (c (n+1)) h) :
    Walk (n+2) (attach f (c (n+1)) (c (n+2)) (s n) (s (n+1))) c s := by
  let g := attach f (c (n+1)) (c (n+2)) (s n) (s (n+1))
  have le (u) (l : u ≤ s n) : g u=f u := if_pos l
  change Walk (n+2) g c s
  refine ⟨(le 0 (by omega)).trans w.blank, w.nonzero,?_,?_,?_,?_⟩
  · intro j hj
    by_cases l : j ≤ n+1
    · exact w.positive _ l
    · rwa [show j = n+2 by omega]
  · intro j hj
    by_cases l : j < n+1
    · exact w.inc _ l
    · rw [show j=n+1 by omega]
      change s (n+1) < s (n+2)
      omega
  · intro j hj
    by_cases l : j < n+1
    · exact w.change _ l
    · rw [show j = n+1 by omega]; exact ne
  · intro j hj
    by_cases l : j ≤ n
    · have m (k) (p : j ≤ k) (q : k ≤ n) : s j ≤ s k := by
        induction k with
        | zero => rw [show j=0 by omega]
        | succ k ih =>
          by_cases z : j ≤ k
          · exact (ih z (by omega)).trans (w.inc k (by omega)).le
          · rw [show j=k+1 by omega]
      have h := m n l le_rfl
      apply ofPairs (by rw [le 0 (by omega),w.blank]; exact (w.positive j (by omega)).ne)
      intro u v e
      rw [le u (by omega),le v (by omega)]
      exact or_iff_not_imp_left.mpr ((w.forced j (by omega)).pair u v e)
    by_cases h : j=n+1
    · subst j
      exact (w.forced (n+1) le_rfl).keep
        (by rw [w.blank]; exact (w.positive (n+1) le_rfl).ne)
    · rw [show j=n+2 by omega]
      exact reaches (w.inc n (by omega)) (by rw [w.blank];exact pos.ne) lt back
end SumDial
