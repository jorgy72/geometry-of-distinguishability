import Geometry.Alternating
import Geometry.Second

/-! The complete set of next totals after an optimal prefix.
One finite optimal prefix and a constant tail achieve every allowed
next total, considered separately.
-/
namespace SumDial
open Alternating
variable {n : ℕ} {f col s : ℕ → ℕ}

theorem Walk.prefix (w : Walk n f col s) (j k) (h : j ≤ k) (u : k ≤ n)
    (t : s k = turn k) : s j = turn j := by
  induction k with
  | zero => rwa [show j = 0 by omega]
  | succ k ih =>
    by_cases e : j ≤ k
    · exact ih e (by omega) (w.prev _ u t)
    · rwa [show j = k+1 by omega]

theorem Walk.stray (w : Walk n f col s) (k) (u : k ≤ n) (t : s k = turn k)
    {h c} (pc : 0 < c) (hh : Forces 2 f c h) (le : h ≤ s k) :
    ∃ j, j ≤ k ∧ h = s j ∧ c = col j := by
  by_cases eq : h = s k
  · exact ⟨k,le_rfl,eq,(hh.self (by omega)).symm.trans (by rw [eq]; exact (w.forced _ u).self (by omega))⟩
  have pos : h ≠ 0 := by
    rintro r
    rw [r] at hh
    have e := hh.self (by omega)
    rw [w.blank] at e
    omega
  have lt : h < s k := by omega
  clear le eq
  induction k with
  | zero =>
    change s 0 = 1 at t
    omega
  | succ k ih =>
    have a := w.between k u t pc hh lt
    by_cases b : h = s k
    · exact ⟨k,by omega,b,(hh.self (by omega)).symm.trans (by rw [b]; exact (w.forced k (by omega)).self (by omega))⟩
    obtain ⟨j,hj,m,e⟩ := ih (by omega) (w.prev k u t) (by omega)
    exact ⟨j,by omega,m,e⟩

theorem turnBack (i : ℕ) : turn i + turn (i+3) = 2*turn (i+2) := by
  have p := turnRec i
  have q : turn (i+3) = turn (i+1)+turn (i+2)+3 := turnRec (i+1)
  omega

theorem Walk.alt (w : Walk n f col s) (i) (u : i+3 ≤ n)
    (t : s (i+3) = turn (i+3)) : col i = col (i+2) := by
  have a := w.prefix i (i+3) (by omega) u t
  have b : s (i+2) = turn (i+2) := w.prev (i+2) u t
  have q := (w.forced (i+2) (by omega)).reflectBack (w.forced (i+3) u)
    (by rw [w.blank];exact (w.positive (i+2) (by omega)).ne) (w.change (i+2) u)
    (w.inc (i+2) u) (t:=s i) (by rw [a,b,t];exact turnBack i)
  exact ((w.forced i (by omega)).self (by omega)).symm.trans (q.self (by omega))

theorem bitPeriod (i : ℕ) : bit (i+2) = bit i := by simp [bit]

theorem Walk.bitSame (w : Walk n f col s) (j k) (h : j < k) (u : k ≤ n)
    (t : s k = turn k) (eq : col j = col k) : bit j = bit k := by
  generalize hv : k-j = v
  induction v using Nat.strong_induction_on generalizing j with
  | h v ih =>
    by_cases lt : j+2 < k
    · have r := w.alt j (by omega) (w.prefix (j+3) k (by omega) u t)
      exact (bitPeriod j).symm.trans
        (ih (k-(j+2)) (by omega) (j+2) lt (r.symm.trans eq) rfl)
    · by_cases e : k=j+2
      · rw [e,bitPeriod]
      · have l : k=j+1 := by omega
        rw [l] at eq
        exact (w.change _ (by omega) eq).elim

def allowed (m z : ℕ) : Prop :=
  2*turn m < z ∨ ∃ j < m, bit j = bit m ∧ turn j + z = 2*turn m

theorem Walk.allowedNext (w : Walk n f col s) (m) (u : m < n)
    (t : s m = turn m) : allowed m (s (m+1)) := by
  have lt := w.inc m u
  by_cases p : 2*turn m < s (m+1)
  · exact .inl p
  let h := 2*turn m-s (m+1)
  have q : h+s (m+1) = 2*s m := by dsimp [h]; omega
  have a := (w.forced m u.le).reflectBack (w.forced (m+1) u)
    (by rw [w.blank];exact (w.positive m u.le).ne) (w.change m u) lt q
  obtain ⟨j,le,e,c⟩ := w.stray m u.le t (w.positive m u.le) a (by omega)
  have l : j < m := by
    by_contra d
    have r : j = m := le_antisymm le (not_lt.mp d)
    subst j
    omega
  have k := w.prefix j m le u.le t
  exact .inr ⟨j,l,w.bitSame j m l u.le t c.symm,by omega⟩

#print axioms Walk.allowedNext
end SumDial
