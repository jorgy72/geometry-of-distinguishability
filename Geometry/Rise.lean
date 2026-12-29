import Geometry.Insert
namespace SumDial
variable {n : ℕ} {f c s r : ℕ → ℕ}

def baseStep (s : ℕ → ℕ) : ℕ → ℕ
  | 0 => 2
  | i+1 => s i + 3

def rise (s : ℕ → ℕ) (i : ℕ) := s (i+1) - (s i + baseStep s i)
def over (s : ℕ → ℕ) (i : ℕ) := s i - turn i

theorem turnStep (i) : turn (i+1) = turn i + baseStep turn i := by
  cases i with
  | zero => rfl
  | succ i =>
    change turn (i+2) = turn (i+1) + (turn i+3)
    rw [turnRec]
    omega

theorem Walk.balance (w : Walk n f c s) (i) (hi : i < n) :
    s (i+1) = s i + baseStep s i + rise s i := by
  have p : s i + baseStep s i ≤ s (i+1) := by
    cases i with
    | zero =>
      exact Forces.pairGap w.blank (w.positive 0 (by omega)) (w.positive 1 hi)
          (w.inc 0 hi) (w.change 0 hi) (w.forced 0 (by omega)) (w.forced 1 hi)
    | succ i =>
      change s (i+1)+(s i+3) ≤ s (i+2)
      have := w.step i hi
      omega
  exact (Nat.add_sub_of_le p).symm

theorem Walk.develop (w : Walk n f c s) (i) (hi : i+2 ≤ n) :
    over s (i+2) = over s i + over s (i+1) + rise s (i+1) := by
  have a := w.bound i (by omega)
  have b := w.bound (i+1) (by omega)
  have h : s (i+2) = s (i+1) + (s i+3) + rise s (i+1) := w.balance (i+1) hi
  have q := turnRec i
  unfold over
  omega

theorem Walk.drop (w : Walk n f c s) (cl : Closed n f c s) (endp : s n < turn (n+1))
    (j) (hj : j+2 ≤ n) (bad : rise s (j+1) < rise s j) :
    turn j + 3 ≤ rise s j := by
  have a := w.balance j (by omega)
  have b : s (j+2) = s (j+1)+(s j+3)+rise s (j+1) := w.balance (j+1) hj
  have bs : 2 ≤ baseStep s j := by cases j <;> simp [baseStep]
  obtain ⟨t,e⟩ : ∃ t, t + s (j+2) = 2*s (j+1) :=
    ⟨2*s (j+1)-s (j+2),by omega⟩
  have v := w.positive (j+1) (by omega)
  have q := (w.forced (j+1) (by omega)).reflectBack (w.forced (j+2) hj)
    (by rw [w.blank];exact v.ne) (w.change (j+1) hj) (w.inc (j+1) hj) e
  have lo (i) (hi : j=i+1) : s i < t := by
    have g : baseStep s j = s i+3 := by rw [hi,baseStep]
    omega
  have h := w.upperEdge cl endp j (by omega) v q lo (w.change j (by omega)).symm
  have y : s j + baseStep s j ≤ t := by
    cases j with
    | zero =>
      exact Forces.pairGap w.blank (w.positive 0 (by omega)) v h
        (w.change 0 (by omega)) (w.forced 0 (by omega)) q
    | succ j =>
      have z := Forces.tripleGap w.blank (w.positive j (by omega)) (w.positive (j+1) (by omega))
        v (w.inc j (by omega)) h (w.change j (by omega)) (w.change (j+1) (by omega))
        (w.forced j (by omega)) (w.forced (j+1) (by omega)) q
      change s (j+1)+(s j+3) ≤ t
      omega
  have := w.bound j (by omega)
  omega

theorem Walk.project (w : Walk n f c s) (i) (hi : i ≤ n) (tight : s i = turn i)
    {x y z : ℕ} {a : ℕ}
    (p : Forces 2 f (c i) x) (q : Forces 2 f (c i) y) (u : Forces 2 f a z)
    (diff : c i ≠ a) (lx : x < z) (ly : y < z)
    (v : ℕ) (big : turn i < v) (eq : v+x+y=2*turn i+z) :
    v = turn (i+1) ∨ turn (i+1)+gap (i+1) ≤ v := by
  have ok : allowed i v := by
    by_cases ub : 2*turn i < v
    · exact .inl ub
    let h := 2*turn i - v
    have a := p.mixed q u (by rw [w.blank];exact (w.positive i hi).ne)
        diff lx ly (t:=h) (by dsimp [h];omega)
    obtain ⟨j,hj,fj,cj⟩ := w.stray i hi tight (w.positive i hi) a
        (by dsimp [h];omega)
    have lower : j < i := by
      by_contra bad
      have e : j=i := le_antisymm hj (not_lt.mp bad)
      subst j
      dsimp [h] at fj
      omega
    have k := w.prefix j i hj hi tight
    exact .inr ⟨j,lower,w.bitSame j i lower hi tight cj.symm,by dsimp [h] at fj;omega⟩
  obtain ⟨f',c',s',w',_,ev⟩ := (spectrum i v big).mpr ok
  rw [← ev]
  exact w'.second _ le_rfl
end SumDial
