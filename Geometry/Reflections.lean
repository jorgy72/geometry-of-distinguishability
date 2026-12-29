import Geometry.Walk

/-! Reflection closes a family of forced targets. This operation needs
the *same* coloring in all the pair constraints. -/
namespace SumDial
variable {f : ℕ → ℕ} {a b c x y z t : ℕ}

theorem ofPairs (blank : f 0 ≠ a)
    (p : ∀ u v : ℕ, u+v=x → f u = a ∨ f v = a) : Forces 2 f a x := by
  intro l len sm
  cases l with
  | nil =>
    have := (p 0 0 (by simpa using sm)).resolve_left blank
    contradiction
  | cons u l =>
    cases l with
    | nil =>
      exact ⟨u,by simp,(p u 0 (by simpa using sm)).resolve_right blank⟩
    | cons v l =>
      cases l with
      | nil =>
        rcases p u v (by simpa using sm) with e|e
        · exact ⟨u,by simp,e⟩
        · exact ⟨v,by simp,e⟩
      | cons w l => simp at len

theorem Forces.different (ha : Forces 2 f a x) (hb : Forces 2 f b y) (e : a ≠ b) :
    x ≠ y := by
  have ax := ha.self (by omega)
  have byy := hb.self (by omega)
  rintro rfl
  exact e (ax.symm.trans byy)

theorem Forces.reflectBack (ha : Forces 2 f a x) (hb : Forces 2 f b y)
    (blank : f 0 ≠ a) (ab : a ≠ b) (lt : x < y) (eq : t+y=2*x) :
    Forces 2 f a t := by
  apply ofPairs blank
  intro u v uv
  by_contra bad
  have q := ha.pair u (x-u) (by omega) fun h => bad (.inl h)
  have r := ha.pair v (x-v) (by omega) fun h => bad (.inr h)
  have s := hb.pair (x-u) (x-v) (by omega) (by omega)
  omega

theorem Forces.noMiddle (blank : f 0 = 0) (pa : 0 < a) (pb : 0 < b) (pc : 0 < c)
    (ab : a ≠ b) (bc : b ≠ c) (xy : x < y) (eq : x+y+3=z)
    (ha : Forces 2 f a x) (hb : Forces 2 f b y) (hc : Forces 2 f c z)
    {d : ℕ} (pd : 0 < d) (hd : Forces 2 f d t) (ty : y < t) (tz : t < z) :
    False := by
  by_cases e : b=d
  · subst d
    have := Forces.tripleGap blank pa pb pc (by omega) tz ab bc ha hd hc
    omega
  · have := Forces.tripleGap blank pa pb pd xy ty ab e ha hb hd
    omega

def gap : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 2
  | i+4 => turn i + 3

theorem turnRec (i : ℕ) : turn (i+2) = turn i + turn (i+1) + 3 := turn.eq_3 i

theorem gapRec (i : ℕ) : gap (i+5) = gap (i+3) + gap (i+4) := by
  cases i with
  | zero => rfl
  | succ i =>
    change gap (i+2+4) = gap (i+4) + gap (i+1+4)
    rw [gap.eq_5,gap.eq_5 i,gap.eq_5 (i+1),turnRec]
    omega

theorem gap_fib (i : ℕ) : gap (i+3) = 2*fib (i+2) := by
  cases i with
  | zero => rfl
  | succ i =>
    change gap (i+4) = 2*fib (i+3)
    exact (gap.eq_5 i).trans (turn_fib i)

theorem turnBound (i : ℕ) : turn (i+1) ≤ 2*turn i+3 := by
  induction i with
  | zero => decide
  | succ i ih =>
    change turn (i+2) ≤ 2*turn (i+1) + 3
    rw [turnRec]
    cases i with
    | zero => decide
    | succ i =>
      change turn (i+1) + turn (i+2) + 3 ≤ 2*turn (i+2)+3
      rw [turnRec]
      omega

variable {n : ℕ} {s col : ℕ → ℕ}

theorem Walk.prev (w : Walk n f col s) (i) (hi : i < n) (e : s (i+1) = turn (i+1)) :
    s i = turn i := by
  have := w.bound i hi.le
  have := w.monotone i hi
  omega

#print axioms Forces.reflectBack
end SumDial
