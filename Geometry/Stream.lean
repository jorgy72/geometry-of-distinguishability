import Geometry.Attach
namespace SumDial
open Alternating
def hue (i) := color (bit i)

theorem hueDiff (i) : hue i ≠ hue (i+1) := by
  simp only [hue,bit.eq_2 i]
  cases bit i <;> decide
theorem huePos (i) : 0 < hue i := by unfold hue;cases bit i <;>decide

def March (s : ℕ → ℕ) (m d : ℕ) : Prop :=
  ∀ j ≥ m, s (j+1) = s j + baseStep s j + d

def layer (s f : ℕ → ℕ) (m : ℕ) : ℕ → ℕ → ℕ
  | 0 => f
  | k+1 => attach (layer s f m k) (hue (m+k+1)) (hue (m+k+2)) (s (m+k)) (s (m+k+1))

variable {n m d : ℕ} {f s : ℕ → ℕ}

theorem phase (w : Walk (n+1) f hue s)
    (a : s (n+1) = s n + baseStep s n + d)
    (b : s (n+2) = s (n+1)+(s n+3)+d) :
    Walk (n+2) (attach f (hue (n+1)) (hue (n+2)) (s n) (s (n+1))) hue s := by
  apply w.grow (huePos _) (hueDiff _) (by omega)
  cases n with
  | zero =>
    change s 1 = s 0 + 2 + d at a
    change s 2 = s 1 + (s 0+3)+d at b
    left
    change 2*s 1 < s 2
    omega
  | succ i =>
    change s (i+2) = s (i+1)+(s i+3)+d at a
    change s (i+3) = s (i+2)+(s (i+1)+3)+d at b
    right
    refine ⟨s i,(w.inc i (by omega)).le,?_,?_⟩
    · change s i+s (i+3) = 2*s (i+2)
      omega
    · change Forces 2 f (color (bit (i+2))) (s i)
      rw [bitPeriod]
      exact w.forced i (by omega)

theorem stages (w : Walk (m+1) f hue s) (t : March s m d) (k : ℕ) :
    Walk (m+k+1) (layer s f m k) hue s := by
  induction k with
  | zero => exact w
  | succ k ih => exact phase ih (t (m+k) (by omega)) (t (m+k+1) (by omega))

theorem preserved (w : Walk (m+1) f hue s) (t : March s m d) (k j u : ℕ)
    (lt : k ≤ j) (small : u ≤ s (m+k)) :
    layer s f m j u = layer s f m k u := by
  have mono (l) (h : k ≤ l) : s (m+k) ≤ s (m+l) := by
    induction l with
    | zero => rw [show k = 0 by omega]
    | succ l ih =>
      by_cases a : k ≤ l
      · exact (ih a).trans ((stages w t l).inc (m+l) (by omega)).le
      · rw [show k=l+1 by omega]
  induction j with
  | zero => rw [show k=0 by omega]
  | succ j ih =>
    by_cases a : k ≤ j
    · have z := small.trans (mono j a)
      rw [layer,attach,if_pos z,ih a]
    · rw [show k=j+1 by omega]

theorem lasting (w : Walk (m+1) f hue s) (t : March s m d) :
    ∃ g, ∀ j, Walk j g hue s := by
  let g (u) := layer s f m u u
  have eq (j u) (l : u ≤ s (m+j)) : g u = layer s f m j u := by
    by_cases a : j ≤ u
    · exact preserved w t j u u a l
    · have b (i) : i ≤ s (m+i) := by
        induction i with
        | zero => omega
        | succ i ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih
            ((stages w t i).inc (m+i) (by omega)))
      exact (preserved w t u j u (by omega) (b u)).symm
  refine ⟨g,?_⟩
  intro j
  have z := stages w t j
  refine ⟨w.blank,w.nonzero,fun i _ => huePos i,fun i a => z.inc i (by omega),
    fun i _ => hueDiff i,?_⟩
  intro i hi
  have le (k) (a : i ≤ k) (b : k ≤ m+j) : s i ≤ s k := by
    induction k with
    | zero => rw [show i=0 by omega]
    | succ k ih =>
      by_cases c : i ≤ k
      · exact (ih c (by omega)).trans (z.inc k (by omega)).le
      · rw [show i=k+1 by omega]
  have sz := le (m+j) (by omega) le_rfl
  apply ofPairs (by rw [eq j 0 (by omega),z.blank];exact (huePos i).ne)
  intro u v e
  rw [eq j u (by omega),eq j v (by omega)]
  exact or_iff_not_imp_left.mpr ((z.forced i (by omega)).pair u v e)

#print axioms lasting
end SumDial
