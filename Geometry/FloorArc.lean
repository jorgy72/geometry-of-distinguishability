import Geometry.Inverse
open Real
namespace Duplex
/-!
  Integer enclosure at scale 10^12. The numerator is a degree-15
  polynomial with a single common denominator.
-/

def Q : ℕ := 1000000000000
noncomputable def code (y : ℕ) := (y:ℝ)/1000000000000
def rawArc (x : ℕ) : ℕ :=
    45045*x*Q^14 + 15015*x^3*Q^12 + 9009*x^5*Q^10 + 6435*x^7*Q^8 +
    5005*x^9*Q^6 + 4095*x^11*Q^4 + 3465*x^13*Q^2 + 3003*x^15
def roundArc (x : ℕ) := rawArc x / (45045*Q^14)
def undo (x d : ℕ) := (roundArc x + 1000000000 - d)*50 / 51

noncomputable section
def shift (d : ℕ) : ℝ := code d - 1/1000

theorem div_floor (A B : ℕ) (b : 0 < B) :
    ((A/B:ℕ):ℝ) ≤ (A:ℝ)/B ∧ (A:ℝ)/B < ((A/B:ℕ):ℝ) + 1 := by
  have v : 0 < (B:ℝ) := by exact_mod_cast b
  rw [le_div_iff₀ v,div_lt_iff₀ v]
  have r : A/B*B ≤ A := Nat.div_mul_le_self A B
  have t : A < (A/B+1)*B := by
    have g := Nat.mod_lt A b
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (A/B)]
    have q := Nat.div_add_mod A B
    omega
  exact ⟨by exact_mod_cast r, by exact_mod_cast t⟩

theorem roundArc_bounds (x : ℕ) :
    code (roundArc x) ≤ approxArc (code x) ∧
    approxArc (code x) < code (roundArc x) + 1/10^12 := by
  have a := div_floor (rawArc x) (45045*Q^14) (by unfold Q; positivity)
  have eq : (rawArc x:ℝ)/((45045*Q^14:ℕ):ℝ) = 1000000000000 * approxArc (code x) := by
    unfold rawArc Q approxArc code
    push_cast
    ring
  rw [eq] at a
  change ((roundArc x:ℕ):ℝ) ≤ _ ∧ _ < ((roundArc x:ℕ):ℝ) + 1 at a
  unfold code at *
  constructor <;> linarith

theorem arc_code {x : ℕ} (hx : region (code x)) :
    code (roundArc x) ≤ arc (code x) ∧
    arc (code x) < code (roundArc x) + 151/10^12 := by
  have a := roundArc_bounds x
  have b := arc_bounds hx
  constructor <;> linarith

theorem inv_bound {x d : ℕ} (hx : region (code x)) (hd : d ≤ 2000000000) :
    |invStep (shift d) (code x) - code (undo x d)| ≤ 200/10^12 := by
  have sub : d ≤ roundArc x+1000000000 := by
    have t := roundArc_bounds x
    have u : code x ≤ approxArc (code x) := by
      have xp : 0 ≤ code x := by linarith [hx.1]
      unfold approxArc
      linarith [show 0 ≤ code x^3 by positivity,show 0 ≤ code x^5 by positivity,
        show 0 ≤ code x^7 by positivity,show 0 ≤ code x^9 by positivity,
        show 0 ≤ code x^11 by positivity,show 0 ≤ code x^13 by positivity,
        show 0 ≤ code x^15 by positivity]
    have high : (1000000000:ℝ) ≤ (roundArc x:ℝ) := by
      have y := hx.1
      unfold code at t u y
      linarith
    have hi : 1000000000 ≤ roundArc x := by exact_mod_cast high
    omega
  have b := div_floor ((roundArc x+1000000000-d)*50) 51 (by decide)
  change (undo x d:ℝ) ≤ _ ∧ _ < (undo x d:ℝ)+1 at b
  rw [Nat.cast_mul,Nat.cast_sub sub,Nat.cast_add] at b
  norm_num at b
  have r := arc_code hx
  unfold invStep h shift code at *
  rw [abs_le]
  constructor <;> linarith

#print axioms inv_bound
end
end Duplex
