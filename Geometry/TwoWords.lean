import Geometry.TwoUnit
import Mathlib.Data.Finset.Image
open Real Finset
noncomputable section
namespace Duplex
/-! A binary assignment for every ordered pair of labels. -/
variable {n l : ℕ}
def slack (l : ℕ) := (1:ℝ)/(1000000*2^l)
def rounds (l : ℕ) := 14*(l+24)
def label (l : ℕ) (i : Fin n) := 400*(i.val+1:ℝ)*slack l

theorem slack0 (l : ℕ) : tiny (slack l) := by
  unfold slack tiny
  refine ⟨by positivity,one_div_le_one_div_of_le (by norm_num) ?_⟩
  linarith [one_le_pow₀ (show (1:ℝ)≤2 by norm_num) (n:=l)]

theorem word_error (l : ℕ) : (19/20:ℝ)^(rounds l) ≤ slack l/10 := by
  have a : (19/20:ℝ)^14 ≤ 1/2 := by norm_num
  unfold rounds slack
  rw [pow_mul]
  refine (pow_le_pow_left₀ (by positivity) a (l+24)).trans ?_
  rw [one_div,inv_pow,pow_add]
  have : 0 < (2:ℝ)^l := by positivity
  field_simp
  norm_num
  linarith only [inv_pos.mpr this]

theorem label_bound (t : n ≤ 2^l) (i : Fin n) : full (label l i) := by
  have y : (i.val:ℝ)+1 ≤ 2^l := by exact_mod_cast (show i.val+1 ≤ 2^l by omega)
  have p := (slack0 l).1
  have r : 2^l * slack l = (1:ℝ)/1000000 := by unfold slack; field_simp; ring
  unfold full label
  rw [abs_of_nonneg (by positivity)]
  linarith [mul_le_mul_of_nonneg_right y p.le]

theorem separated {i j : Fin n} (t : i < j) :
    label l i+400*slack l ≤ label l j := by
  have p : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from t)
  unfold label
  linarith only [mul_le_mul_of_nonneg_right p (slack0 l).1.le]

theorem unique_label {i j : Fin n} {x : ℝ}
    (a : hit x (label l i) (slack l)) (b : hit x (label l j) (slack l)) : i=j := by
  have v := abs_le.mp a
  have w := abs_le.mp b
  rcases lt_trichotomy i j with p|p|p
  · linarith [separated (l:=l) p,(slack0 l).1]
  · exact p
  · linarith [separated (l:=l) p,(slack0 l).1]

theorem is_target {m t : ℝ} (w : full m) (r : tiny t) :
    Target (g+t+m) (g+t-m) := by
  have a := abs_le.mp w
  unfold Target g
  rw [abs_le]
  exact ⟨⟨by linarith,by linarith⟩,by linarith [r.1],by linarith [r.2]⟩

def edge (l : ℕ) (i j : Fin n) (w : List Bool) :=
  w.length=2*rounds l ∧
  encodes (mapBase (first w)) (label l i) (slack l) ∧
  encodes (mapBase (second w)) (label l j) (slack l)

theorem words (t : n ≤ 2^l) (i j : Fin n) : ∃ w : List Bool, edge l i j w := by
  have a := is_target (label_bound t i) (slack0 l)
  have b := is_target (label_bound t j) (slack0 l)
  obtain ⟨w,f,u,v⟩ := paired_control (rounds l) a b
  have h := word_error l
  exact ⟨w,f,⟨u.1.trans h,u.2.trans h⟩,⟨v.1.trans h,v.2.trans h⟩⟩

theorem need_one (t : n ≤ 2^l) {i j : Fin n} {w : List Bool}
    (a : edge l i j w) {z : ℝ} (hz : |z-tau| ≤ slack l/10)
    {e : Edit} {L : Finset ℝ} (ok : allowed L e) (b : detect z (test w e)) :
    e ≠ none ∧ ∃ x ∈ L, hit x (label l i) (slack l) ∨ hit x (label l j) (slack l) := by
  rcases e with _|⟨c,x⟩
  · exact False.elim (zero_fails (label_bound t i) (label_bound t j) (slack0 l)
        hz a.2.1 a.2.2 b)
  refine ⟨by simp, x,ok.1,?_⟩
  cases c
  · rw [score_left] at b
    exact .inl (score_near (label_bound t i) (slack0 l) hz a.2.1 b)
  · rw [score_right] at b
    exact .inr (score_near (label_bound t j) (slack0 l) hz a.2.2 b)

theorem can_edit (t : n ≤ 2^l) {i j : Fin n} {w : List Bool}
    (a : edge l i j w) {z : ℝ} (hz : |z-tau| ≤ slack l/10)
    {L : Finset ℝ} (got : level (label l i) ∈ L ∨ level (label l j) ∈ L) :
    ∃ e, allowed L e ∧ correct z (test w e) := by
  rcases got with b|b
  · refine ⟨some (false,_),⟨b,(valid_level (label_bound t i)).1⟩,?_⟩
    rw [score_left]
    exact score_level (label_bound t i) (slack0 l) hz a.2.1
  · refine ⟨some (true,_),⟨b,(valid_level (label_bound t j)).1⟩,?_⟩
    rw [score_right]
    exact score_level (label_bound t j) (slack0 l) hz a.2.2

#print axioms words
#print axioms unique_label
#print axioms need_one
#print axioms can_edit
end Duplex
