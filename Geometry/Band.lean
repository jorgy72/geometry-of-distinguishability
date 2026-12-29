import Geometry.Rotation
/-! Selecting the cue amplitude and the final readout by bounded
rational parameters. No root enters the physical weights. -/
open Real
namespace Mirror
noncomputable section
variable {d h p j A e D G : ℝ}

def gain (d : ℝ) := 1+1/(100*d)
def scale (d : ℝ) : ℕ := ⌈100*√d⌉₊
def reach (p A e : ℝ) := p*(A*e^2)
def amplitude (j : ℝ) := 1/(100000*j)
def band (j : ℝ) := 1/(10^14*j)

structure Square (p A e D G : ℝ) : Prop where
  pp : 0 < p
  ph : p ≤ 1/8
  ca : 28/1000 ≤ A
  cb : A ≤ 31/1000
  drive : Drive e
  dp : 0 < D
  dh : D ≤ 1/10000
  strength : 10*D ≤ reach p A e
  read : |G-(p-35*reach p A e)| ≤ D

theorem Anchor.eighth (a : Anchor d h p) : p ≤ 1/8 := by
  have b := mul_le_mul_of_nonneg_right a.size (sq_nonneg p)
  nlinarith [a.hi]

theorem Anchor.sqrt (a : Anchor d h p) :
    171/1000 ≤ √d*p ∧ √d*p ≤ 174/1000 := by
  have k : (√d*p)^2 = d*p^2 := by rw [mul_pow,sq_sqrt a.dp.le]
  have w := mul_pos (Real.sqrt_pos.mpr a.dp) a.pos
  constructor <;> nlinarith [a.lo,a.hi]

theorem Anchor.scale (a : Anchor d h p) :
    1 ≤ (Mirror.scale d:ℝ) ∧ (Mirror.scale d:ℝ) ≤ 101*d ∧
    17 ≤ (Mirror.scale d:ℝ)*p ∧ (Mirror.scale d:ℝ)*p ≤ 176/10 := by
  have q := a.dp
  have t : 1 ≤ √d := by nlinarith [Real.sqrt_nonneg d,Real.sq_sqrt q.le,a.size]
  have i : √d ≤ d := by nlinarith [Real.sq_sqrt q.le]
  have j := Nat.le_ceil (100*√d)
  have k := Nat.ceil_lt_add_one (show 0 ≤ 100*√d by positivity)
  have l := mul_le_mul_of_nonneg_right j a.pos.le
  have u := mul_le_mul_of_nonneg_right k.le a.pos.le
  unfold Mirror.scale
  exact ⟨by linarith,by linarith [a.size],by linarith [a.sqrt.1],
    by linarith [a.sqrt.2,a.eighth]⟩

theorem measured (a : Anchor d h p) (l : 17 ≤ j*p) (u : j*p ≤ 176/10) :
    17 ≤ j*(h*p) ∧ j*(h*p) ≤ 177/10 := by
  have t := mul_le_mul l a.one (by norm_num) (by linarith)
  have y := mul_le_mul u a.ceiling a.hp.le (by norm_num)
  exact ⟨by linarith,by linarith⟩

theorem settings (a : Anchor d h p) (l : 17 ≤ j*p) (u : j*p ≤ 176/10) :
    |(17/j)/(h*p)-1| ≤ 4/100 ∧
    5/10000000 ≤ amplitude j/(h*p) ∧ Drive (amplitude j/(h*p)) := by
  obtain ⟨q,r⟩ := measured a l u
  have b : 0 < j*(h*p) := by linarith
  have m : 0 < 100000*(j*(h*p)) := by positivity
  rw [div_div,amplitude,div_div]
  rw [show 100000*j*(h*p)=100000*(j*(h*p)) by ring]
  have i : 96/100 ≤ 17/(j*(h*p)) := (le_div_iff₀ b).mpr (by linarith)
  have k : 17/(j*(h*p)) ≤ 1 := (div_le_iff₀ b).mpr (by linarith)
  exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,
    (le_div_iff₀ m).mpr (by linarith),
    ⟨one_div_pos.mpr m,(div_le_iff₀ m).mpr (by linarith)⟩⟩

theorem target_size (q : 1 ≤ j) :
    0 < band j ∧ band j ≤ 1/10000 := by
  have k : 0 < j := by linarith
  unfold band
  exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by linarith)⟩

theorem strong (q : 1 ≤ j) (l : 17 ≤ j*p) (c : 28/1000 ≤ A)
    (m : 5/10000000 ≤ e) : 10*band j ≤ reach p A e := by
  have h : 0 < j := by linarith
  have i := mul_le_mul c (pow_le_pow_left₀ (by norm_num) m 2)
    (by norm_num) (by linarith)
  have t := mul_le_mul l i (by norm_num) (by linarith)
  unfold band reach
  rw [← mul_div_assoc]
  exact (div_le_iff₀ (by positivity)).mpr (by linarith)

#print axioms settings
end
end Mirror
