import Geometry.Band
/-! The physical weights use only d and an integer q with a uniform bound. -/
namespace Mirror
noncomputable section
variable {p A e D G : ℝ} {d q : ℕ}

def H (d : ℕ) := gain d
def J (d : ℕ) := scale d
def theta (d : ℕ) := (17:ℝ)/J d
def delta (d : ℕ) := amplitude (J d)
def eps (d : ℕ) (p : ℝ) := delta d/(H d*p)
def size (d : ℕ) := band (J d)
def gap (d q : ℕ) := (q:ℝ)*size d
def factor (d : ℕ) (p : ℝ) := curve (bend (H d) p) (central (H d) p) d

structure Tune (d q : ℕ) (p : ℝ) : Prop where
  atp : Anchor (d:ℝ) (H d) p
  square : Square p (factor d p) (eps d p) (size d) (gap d q)

theorem thin (c : A ≤ 31/1000) (h : Drive e) :
    A*e^2 ≤ 1/10000 := by
  linarith [mul_le_mul c (pow_le_pow_left₀ h.pos.le h.hi 2) (sq_nonneg _) (by norm_num)]

theorem Square.room (s : Square p A e D G) : 0 < reach p A e := by
  linarith [s.strength,s.dp]

theorem Square.height (s : Square p A e D G) : D ≤ G ∧ G ≤ 1/8 := by
  have m : reach p A e ≤ p*(1/10000) :=
    mul_le_mul_of_nonneg_left (thin s.cb s.drive) s.pp.le
  obtain ⟨x,y⟩ := abs_le.mp s.read
  exact ⟨by linarith [s.strength,s.pp],by linarith [s.strength,s.ph,s.room]⟩

theorem Tune.cue (a : Tune d q p) :
    |theta d/(H d*p)-1| ≤ 4/100 :=
  (settings a.atp a.atp.scale.2.2.1 a.atp.scale.2.2.2).1

theorem Tune.integer (a : Tune d q p) : (q:ℝ) ≤ 18*10^14 := by
  have t := a.square
  have u := t.strength
  have v := (abs_le.mp t.read).2
  have g : gap d q ≤ p := by linarith [t.dp]
  have l : (1:ℝ) ≤ J d := a.atp.scale.1
  have w : 0 < (10:ℝ)^14*J d := by
    have : (0:ℝ) < J d := by linarith
    positivity
  unfold gap size band at g
  rw [← mul_div_assoc,mul_one] at g
  have j := (div_le_iff₀ w).mp g
  have y : (J d:ℝ)*p ≤ 176/10 := a.atp.scale.2.2.2
  linarith

theorem tune (s : 2 ≤ d) : ∃ (q : ℕ) (p : ℝ), Tune d q p := by
  obtain ⟨p,(a : Anchor (d:ℝ) (H d) p),_⟩ := all_turns s
  have l : 17 ≤ (J d:ℝ)*p := a.scale.2.2.1
  have j : 1 ≤ (J d:ℝ) := a.scale.1
  have y := settings a l a.scale.2.2.2
  have i : Drive (eps d p) := y.2.2
  have c : 28/1000 ≤ factor d p := a.curve.1
  have b : factor d p ≤ 31/1000 := a.curve.2
  have m : 10*size d ≤ reach p (factor d p) (eps d p) := strong j l c y.2.1
  have g : reach p (factor d p) (eps d p) ≤ p*(1/10000) :=
    mul_le_mul_of_nonneg_left (thin b i) a.pos.le
  let x := p-35*reach p (factor d p) (eps d p)
  have z : 0 ≤ x := by unfold x; linarith [a.pos]
  have u : 0 < size d := (target_size j).1
  let r := ⌊x/size d⌋₊
  have f : (r:ℝ)*size d ≤ x := (le_div_iff₀ u).mp (Nat.floor_le (div_nonneg z u.le))
  have w : x < ((r:ℝ)+1)*size d := (div_lt_iff₀ u).mp (Nat.lt_floor_add_one _)
  refine ⟨r,p,a,a.pos,a.eighth,c,b,i,u,(target_size j).2,m,?_⟩
  change |(r:ℝ)*size d-x| ≤ size d
  exact abs_le.mpr ⟨by linarith,by linarith⟩

#print axioms tune
end
end Mirror
