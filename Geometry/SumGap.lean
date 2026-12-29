import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
Every short representation of a target must use a summand
with its prescribed color. For positive sums up to the dial limit,
lists of length at most k amount to length k padded with blanks.
-/
namespace SumDial

def Forces (k : ℕ) (f : ℕ → ℕ) (i s : ℕ) : Prop :=
  ∀ l : List ℕ, l.length ≤ k → l.sum = s → ∃ x ∈ l, f x = i

variable {k s t i j b : ℕ} {f : ℕ → ℕ}

theorem Forces.residual (h : Forces k f i s) (z : ℕ) (l : List ℕ)
    (hl : l.length < k) (hs : z + l.sum = s)
    (hne : ∀ x ∈ l, f x ≠ i) : f z = i := by
  obtain ⟨x,hx,he⟩ := h (z :: l) (by simp; omega) (by simpa using hs)
  rcases List.mem_cons.mp hx with rfl | hx
  · exact he
  · exact (hne x hx he).elim

theorem nmul (a b : ℕ) : a • b = a*b := rfl

theorem Forces.self (h : Forces k f i s) (hk : 1 ≤ k) : f s = i :=
  h.residual s [] (by simp; omega) (by simp) (by simp)

private theorem straddle (P : ℕ → Prop) (s b : ℕ) (hn : ¬ P b)
    (add : ∀ x y, x ≤ b → b ≤ y → y ≤ s → P x → P y → P (x+y-b))
    (m x y : ℕ) (hx : x ≤ b) (hy : b ≤ y) (h : y ≤ s)
    (gap : y-x ≤ m) (px : P x) (py : P y) : False := by
  induction m generalizing x y with
  | zero => exact hn (by rwa [show b=x by omega])
  | succ m ih =>
    have xs : x < b := by
      by_contra bad
      exact hn (by rwa [show b=x by omega])
    have ys : b < y := by
      by_contra bad
      exact hn (by rwa [show b=y by omega])
    have z := add x y hx hy h px py
    by_cases e : x+y-b ≤ b
    · exact ih _ y e hy h (by omega) z py
    · exact ih x _ hx (by omega) (by omega) (by omega) px z

private theorem descend (P : ℕ → Prop) (s b : ℕ) (hp : 0 < b)
    (step : ∀ x, b ≤ x → x ≤ s → P x → P (x-b))
    (a : ℕ) (h : a ≤ s) (pa : P a) : ∃ x ≤ b, P x := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases u : a ≤ b
    · exact ⟨_,u,pa⟩
    · exact ih (a-b) (by omega) (by omega) (step _ (by omega) h pa)

theorem Forces.spacing (hk : 2 ≤ k) (hs : Forces k f i s) (ht : Forces k f j t)
    (ne : i ≠ j) (pos : 0 < s) (lt : s < t) : (k-1)*s < t := by
  by_contra bad
  let m := t / s
  let d := t % s
  have sm : m*s + d = t := by
    dsimp [m,d]
    rw [Nat.mul_comm, Nat.add_comm, Nat.mod_add_div]
  have dm : d < s := Nat.mod_lt _ pos
  have mp : 1 ≤ m := (Nat.le_div_iff_mul_le pos).mpr (by simpa using lt.le)
  have mm : m ≤ k - 1 := by
    by_contra h
    have u := Nat.mul_lt_mul_of_pos_right (show k - 1 < m by omega) pos
    omega
  have ci := hs.self (by omega)
  have dp : 0 < d := by
    by_contra u
    obtain ⟨x,hx,cx⟩ := ht (List.replicate m s) (by simp; omega) (by
      rw [List.sum_replicate,nmul]
      omega)
    rw [(List.mem_replicate.mp hx).2,ci] at cx
    exact ne cx
  have mk : m+2 ≤ k := by
    by_contra u
    have eq : k-1=m := by
      clear bad
      omega
    rw [eq] at bad
    omega
  have decomp : s + d + (m-1)*s = t := by
    have u : m*s = (m-1)*s+s := by rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel mp]
    omega
  have fj : ∀ z (l : List ℕ), l.length ≤ 2 → z+l.sum=s+d →
      (∀ x ∈ l, f x=i) → f z=j := by
    intro z l le goal all
    apply ht.residual z (l ++ List.replicate (m-1) s)
    · rw [List.length_append,List.length_replicate]
      omega
    · rw [List.sum_append,List.sum_replicate,nmul]
      omega
    · intro x mem
      rcases List.mem_append.mp mem with e|e
      · rw [all _ e]
        exact ne
      · rw [(List.mem_replicate.mp e).2,ci]
        exact ne
  have fd := fj d [s] (by simp) (by simp [Nat.add_comm]) (by simpa using ci)
  have flip : ∀ z, z ≤ s → f z = j → f (s-z)=i := by
    intro z le cz
    apply hs.residual _ [z] (by simp; omega) (by simp; omega)
    simpa [cz] using ne.symm
  let P := fun x => f x = i
  have lower : ∀ x, d ≤ x → x ≤ s → P x → P (x-d) := by
    intro x le up ex
    have u := fj (s+d-x) [x] (by simp) (by simp; omega) (by simpa using ex)
    have q := flip _ (by omega) u
    rwa [show s-(s+d-x)=x-d by omega] at q
  obtain ⟨x,xle,cx⟩ := descend P s d dp lower s le_rfl ci
  refine straddle P s d (fun h => ne (Eq.trans (Eq.symm h) fd)) ?_ s x s xle dm.le le_rfl
    (by omega) cx ci
  intro u v lu lv hv pu pv
  have z := fj (s+d-(u+v)) [u,v] (by simp) (by simp; omega) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl|rfl)
    · exact pu
    · exact pv)
  have q := flip _ (by omega) z
  rwa [show s-(s+d-(u+v))=u+v-d by omega] at q

end SumDial
