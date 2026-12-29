import Geometry.Shape
/-! Slopes, motion toward the anchor, bounds for iterates. -/
namespace Mirror
noncomputable section
open Real Set
variable {f : ℝ → ℝ} {l u d h p x y z : ℝ}

def secants (f : ℝ → ℝ) (l u : ℝ) :=
  ∀ {x y}, basin x → basin y → x ≤ y → l*(y-x) ≤ f y-f x ∧ f y-f x ≤ u*(y-x)

theorem basin.ordered (a : basin x) (b : basin y) (m : x ≤ z) (n : z ≤ y) : basin z :=
  abs_le.mpr ⟨by linarith [(abs_le.mp a).1],by linarith [(abs_le.mp b).2]⟩

theorem secants.bounds (s : secants f l u) (ll : 0 ≤ l) (t : u ≤ 1)
    (a : basin x) (b : basin y) : |f x-f y| ≤ |x-y| := by
  rcases le_total x y with i|i
  · obtain ⟨m,n⟩ := s a b i
    rw [abs_of_nonpos (sub_nonpos.mpr i)]
    have k := mul_le_mul_of_nonneg_right t (sub_nonneg.mpr i)
    have j := mul_nonneg ll (sub_nonneg.mpr i)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  obtain ⟨m,n⟩ := s b a i
  rw [abs_of_nonneg (sub_nonneg.mpr i)]
  have k := mul_le_mul_of_nonneg_right t (sub_nonneg.mpr i)
  have j := mul_nonneg ll (sub_nonneg.mpr i)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem Anchor.secs (a : Anchor d h p) :
    secants (base h p) (floorRate d) (roofRate d) := by
  intro x y i j k
  rcases k.eq_or_lt with rfl|t
  · simp
  obtain ⟨c,n,w⟩ := exists_hasDerivAt_eq_slope (base h p) (slope h p) t
    a.cont.continuousOn (fun z _ => a.at_point z)
  obtain ⟨l,u⟩ := a.slopes (i.ordered j n.1.le n.2.le)
  rw [w] at l u
  exact ⟨(le_div_iff₀ (sub_pos.mpr t)).mp l,(div_le_iff₀ (sub_pos.mpr t)).mp u⟩

theorem Anchor.inward (a : Anchor d h p) (m : basin x) :
    |base h p x-1| ≤ |x-1| := by
  simpa only [a.fixed] using secants.bounds (f:=base h p) (l:=floorRate d) (u:=roofRate d) a.secs a.rates.1.le a.rates.2.2 m center

theorem Anchor.in_basin (a : Anchor d h p) (m : basin x) :
    basin (base h p x) := (a.inward m).trans m

theorem Anchor.it_in (a : Anchor d h p) (n : ℕ) (m : basin x) :
    |(base h p)^[n] x-1| ≤ |x-1| := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (a.inward (ih.trans m)).trans ih

theorem Anchor.it_basin (a : Anchor d h p) (n : ℕ) (m : basin x) :
    basin ((base h p)^[n] x) := (a.it_in n m).trans m

theorem Anchor.it_sec (a : Anchor d h p) (n : ℕ) :
    secants ((base h p)^[n]) (floorRate d ^ n) (roofRate d ^ n) := by
  induction n with
  | zero =>
    intro x y _ _ _
    simp
  | succ n ih =>
    intro x y i j k
    obtain ⟨l,u⟩ := ih i j k
    have b := a.rates.1
    have c := b.trans_le a.rates.2.1
    have t := sub_nonneg.mp ((mul_nonneg (pow_nonneg b.le n) (sub_nonneg.mpr k)).trans l)
    obtain ⟨e,f⟩ := a.secs (a.it_basin n i) (a.it_basin n j) t
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',pow_succ',pow_succ',
      mul_assoc,mul_assoc]
    exact ⟨(mul_le_mul_of_nonneg_left l b.le).trans e,
      f.trans (mul_le_mul_of_nonneg_left u c.le)⟩

theorem Anchor.it_fix (a : Anchor d h p) (n : ℕ) : (base h p)^[n] 1 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,a.fixed]

#print axioms Anchor.it_sec
end
end Mirror
