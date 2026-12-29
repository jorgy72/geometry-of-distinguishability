import Geometry.CurvePower
import Geometry.Return
/-! Every ring size gives a scalar full turn passing the same test. -/
namespace Mirror
noncomputable section
variable {n d : ℕ} {h p r : ℝ}

theorem bernoulli (l : 0 ≤ r) (n : ℕ) : 1+n*(r-1) ≤ r^n := by
  have q := one_add_mul_le_pow (a:=r-1) (by linarith) n
  rwa [show 1+(r-1)=r by ring] at q

theorem reciprocal (l : 0 ≤ r) (u : r ≤ 1) (n : ℕ) :
    (1+n*(1-r))*r^n ≤ 1 := by
  have q := one_add_mul_le_pow (a:=1-r) (by linarith) n
  have z := mul_le_mul_of_nonneg_right q (pow_nonneg l n)
  rw [← mul_pow] at z
  exact z.trans (pow_le_one₀ (mul_nonneg (by linarith) l) (by nlinarith [sq_nonneg (1-r)]))

theorem Anchor.rate (a : Anchor (d:ℝ) h p) : Rate (central h p^d) := by
  have q := bernoulli a.c1.le d
  have z := reciprocal a.c1.le a.c2 d
  have t : 195/10000 ≤ d*(1-central h p) := by
    unfold central
    linarith [a.gain,a.b1]
  have j : -(205/10000) ≤ d*(central h p-1) := by
    unfold central
    linarith [a.gain,a.b2]
  have m := mul_le_mul_of_nonneg_right t (pow_nonneg a.c1.le d)
  exact ⟨by linarith,by linarith⟩

theorem Anchor.curve (a : Anchor (d:ℝ) h p) :
    28/1000 ≤ Mirror.curve (bend h p) (central h p) d ∧
    Mirror.curve (bend h p) (central h p) d ≤ 31/1000 := by
  obtain ⟨q,w⟩ := curve_bounds a.bp.le a.c1.le a.c2 d
  have t := pow_le_pow_left₀ (by norm_num) a.rate.lo 2
  have p0 := mul_le_mul a.b1 t (by norm_num) (mul_nonneg a.dp.le a.bp.le)
  exact ⟨by linarith,by linarith [a.b2]⟩

theorem Anchor.limits (a : Anchor (d:ℝ) h p) :
    975/1000 ≤ floorRate d ^ d ∧ roofRate d ^ d ≤ 985/1000 := by
  have q := bernoulli a.rates.1.le d
  have z := reciprocal (a.rates.1.le.trans a.rates.2.1) a.rates.2.2 d
  constructor
  · have e : d*(floorRate d-1) = -(25/1000) := by
      unfold floorRate
      linarith [mul_div_cancel₀ ((25:ℝ)/1000) a.dp.ne']
    linarith
  · rw [show (d:ℝ)*(1-roofRate d) = 16/1000 by
        unfold roofRate
        linarith [mul_div_cancel₀ ((16:ℝ)/1000) a.dp.ne']] at z
    linarith

theorem Anchor.tail (a : Anchor (d:ℝ) h p) (k : n ≤ d+1) :
    96/100 ≤ floorRate d ^ n ∧ roofRate d ^ n ≤ 1 := by
  have t : (n:ℝ) ≤ d+1 := by simpa using (Nat.cast_le.mpr k : (n:ℝ) ≤ ((d+1:ℕ):ℝ))
  have q := bernoulli a.rates.1.le n
  have b : (25:ℝ)/1000/d ≤ 125/10000 := (div_le_iff₀ a.dp).mpr (by linarith [a.size])
  have m := a.dp
  have z := mul_le_mul_of_nonneg_right t (show 0 ≤ (25:ℝ)/1000/d by positivity)
  refine ⟨?_,pow_le_one₀ (a.rates.1.le.trans a.rates.2.1) a.rates.2.2⟩
  unfold floorRate at *
  linarith [mul_div_cancel₀ ((25:ℝ)/1000) a.dp.ne']

theorem Anchor.ok (a : Anchor (d:ℝ) h p) :
    Bend ((base h p)^[d]) (central h p ^ d) (Mirror.curve (bend h p) (central h p) d) := by
  refine ⟨a.rate,a.curve.1,a.curve.2,a.cont.iterate d,a.it_fix d,?_,a.turn_order⟩
  intro x y i j k
  obtain ⟨q,w⟩ := a.it_sec d i j k
  exact ⟨(mul_le_mul_of_nonneg_right a.limits.1 (sub_nonneg.mpr k)).trans q,
    w.trans (mul_le_mul_of_nonneg_right a.limits.2 (sub_nonneg.mpr k))⟩

theorem all_turns (k : 2 ≤ d) :
    ∃ p, Anchor (d:ℝ) (1+1/(100*(d:ℝ))) p ∧
      ∃ r A, Bend ((base (1+1/(100*(d:ℝ))) p)^[d]) r A := by
  have s : (2:ℝ) ≤ d := Nat.ofNat_le_cast.mpr k
  have g : 0 < (d:ℝ) := by linarith
  obtain ⟨p,a⟩ := anchor_exists s (h:=1+1/(100*(d:ℝ))) (by
    rw [add_sub_cancel_left]
    field_simp
    ring)
  exact ⟨p,a,_,_,a.ok⟩

#print axioms all_turns
end
end Mirror
