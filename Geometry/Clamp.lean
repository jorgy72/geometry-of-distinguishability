import Geometry.Clock
import Geometry.Penalty
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
/-!
  Scalar equations of the last challenge with named edits. The auxiliary
  coordinates are included in the budget even though they have no feedback.
-/
open Real Finset
noncomputable section
namespace Dials
namespace Edge

abbrev Place (k : ℕ) := (Fin k ⊕ Fin k) ⊕ (Bool ⊕ Fin (4*k-1))
variable {k : ℕ}

theorem width (hk : 0 < k) : Fintype.card (Place k) = 6*k+1 := by
  simp only [Place,Fintype.card_sum,Fintype.card_fin,Fintype.card_bool]
  omega

def A (i : Fin k) : Place k := .inl (.inl i)
def B (i : Fin k) : Place k := .inl (.inr i)
def latch (k : ℕ) : Place k := .inr (.inl false)
def timer (k : ℕ) : Place k := .inr (.inl true)
def sideA (k : ℕ) : Finset (Place k) := univ.image A
def sideB (k : ℕ) : Finset (Place k) := univ.image B

@[simp] theorem card_a : (sideA k).card = k := by
  have h : Function.Injective (@A k) := by intro i j e; simpa [A] using e
  simp [sideA,card_image_of_injective _ h]

@[simp] theorem card_b : (sideB k).card = k := by
  have h : Function.Injective (@B k) := by intro i j e; simpa [B] using e
  simp [sideB,card_image_of_injective _ h]

structure Edit (k : ℕ) where
  chosen : Finset (Place k)
  value : Place k → ℝ

def read (e : Edit k) (p : Place k) (x : ℝ) : ℝ :=
  if p ∈ e.chosen then e.value p else x

def Legal (e : Edit k) (L : Finset ℝ) : Prop :=
  e.chosen.card ≤ k ∧ ∀ p ∈ e.chosen, e.value p ∈ L ∧ |e.value p| ≤ 1

theorem read_bound {e : Edit k} {L : Finset ℝ} (he : Legal e L) (p : Place k)
    {x : ℝ} (hx : |x| ≤ 1) : |read e p x| ≤ 1 := by
  unfold read
  split
  · exact (he.2 p ‹_›).2
  · exact hx

def loss (i : Fin k) (u v : Fin k → ℝ) : ℝ :=
  cost (u i + v i) + ∑ j, (cost (u i-u j) + cost (v i-v j))

theorem loss_basic (i : Fin k) (u v : Fin k → ℝ) :
    cost (u i + v i) ≤ loss i u v ∧ ∀ j,
    cost (u i-u j) ≤ loss i u v ∧ cost (v i-v j) ≤ loss i u v := by
  have pp (j : Fin k) := add_nonneg (cost_nonneg (u i-u j)) (cost_nonneg (v i-v j))
  unfold loss
  refine ⟨le_add_of_nonneg_right (sum_nonneg (fun j _ => pp j)),?_⟩
  intro j
  have a := single_le_sum (f:=fun t => cost (u i-u t) + cost (v i-v t))
    (fun t _ => pp t) (mem_univ j)
  have b := a.trans (le_add_of_nonneg_left (cost_nonneg (u i+v i)))
  exact ⟨(le_add_of_nonneg_right (cost_nonneg (v i-v j))).trans b,
    (le_add_of_nonneg_left (cost_nonneg (u i-u j))).trans b⟩

theorem loss_pos (i : Fin k) (u v : Fin k → ℝ) : 0 ≤ loss i u v :=
  (cost_nonneg _).trans (loss_basic i u v).1

def penalty (i : Fin k) (e : Edit k) (a b : ℝ) :=
  loss i (fun j => read e (A j) a) (fun j => read e (B j) b)

def tau : ℝ := 1/10
def scale : ℝ := 1/16777216

def tickOut (m : ℕ) (e : Edit k) := tanh (rate * read e (timer k) (clock m))

def readout (i : Fin k) (e : Edit k) (m : ℕ) (a b : ℝ) (c : Bool) :=
  tau + tanh (2 * read e (latch k) (if c then 0 else memory m)) +
  scale * tickOut m e - penalty i e a b

def correct (z : ℝ) (f : Bool → ℝ) := f false ≤ -z ∧ z ≤ f true

def detect (z : ℝ) (f : Bool → ℝ) := correct z f ∨ (f true ≤ -z ∧ z ≤ f false)

theorem negative (i : Fin k) {e : Edit k} (m : ℕ) (a b : ℝ)
    (hs : latch k ∉ e.chosen) :
    readout i e m a b false < -(7/10) := by
  have w := memory_bound (m+1)
  rw [memory] at w
  have h := (abs_lt.mp (tanh_small (rate * read e (timer k) (clock m)))).2
  have r : 0 ≤ penalty i e a b := loss_pos _ _ _
  simp only [readout,show read e (latch k) (memory m) = memory m from if_neg hs,
    Bool.false_eq_true,if_false,tau,scale,tickOut]
  linarith

theorem margin_iff (i : Fin k) {e : Edit k} (m : ℕ) (a b z : ℝ)
    (hz : 0 < z) (hz' : z ≤ 7/10) :
    detect z (readout i e m a b) ↔
      latch k ∉ e.chosen ∧ penalty i e a b ≤ tau + scale * tickOut m e - z := by
  by_cases hs : latch k ∈ e.chosen
  · have eq : readout i e m a b false = readout i e m a b true := by
      simp only [readout,read,hs,if_true]
    simp only [detect,correct,eq,hs,not_true_eq_false,false_and]
    constructor
    · rintro (⟨x,y⟩|⟨x,y⟩) <;> linarith
    · exact False.elim
  · have q := negative i m a b hs
    have p : readout i e m a b true = tau + scale * tickOut m e - penalty i e a b := by
      simp [readout,read,hs]
    simp only [detect,correct,p,hs,not_false_eq_true,true_and]
    constructor
    · rintro (⟨_,s⟩|⟨_,s⟩) <;> linarith
    · intro s
      exact .inl ⟨by linarith,by linarith⟩

theorem small_arg {z l : ℝ} (h : |z| ≤ 2) (a : cost z ≤ l)
    (b : l < 1/8388608) : |z| < 1/16 := by
  have d : |z|^2 / 16384 ≤ cost z := by rw [sq_abs]; exact cost_lower z h
  nlinarith

theorem forced {a b : ℝ} {i : Fin k} {e : Edit k} {L : Finset ℝ}
    (he : Legal e L) (ha : 1/10 ≤ a) (hb : 1/10 ≤ b) (ma : |a| ≤ 1) (mb : |b| ≤ 1)
    (cheap : penalty i e a b < 1/8388608) :
    e.chosen = sideA k ∨ e.chosen = sideB k := by
  by_cases u : sideA k ⊆ e.chosen
  · exact .inl (eq_of_subset_of_card_le u (by rw [card_a]; exact he.1)).symm
  by_cases v : sideB k ⊆ e.chosen
  · exact .inr (eq_of_subset_of_card_le v (by rw [card_b]; exact he.1)).symm
  obtain ⟨r,hr,mr⟩ := not_subset.mp u
  obtain ⟨s,hs,ms⟩ := not_subset.mp v
  obtain ⟨p,_,rfl⟩ := mem_image.mp hr
  obtain ⟨q,_,rfl⟩ := mem_image.mp hs
  let X := fun j => read e (A j) a
  let Y := fun j => read e (B j) b
  have x (j : Fin k) := abs_le.mp (show |X j| ≤ 1 from read_bound he _ ma)
  have y (j : Fin k) := abs_le.mp (show |Y j| ≤ 1 from read_bound he _ mb)
  have p0 : X p = a := if_neg mr
  have q0 : Y q = b := if_neg ms
  have d := loss_basic i X Y
  have d0 := small_arg (show |X i+Y i| ≤ 2 by
    rw [abs_le]; constructor <;> linarith [x i,y i]) d.1 cheap
  have d1 := small_arg (show |X i-X p| ≤ 2 by
    rw [abs_le]; constructor <;> linarith [x i,x p]) (d.2 p).1 cheap
  have d2 := small_arg (show |Y i-Y q| ≤ 2 by
    rw [abs_le]; constructor <;> linarith [y i,y q]) (d.2 q).2 cheap
  exfalso
  linarith [(abs_lt.mp d0).2,(abs_lt.mp d1).1,(abs_lt.mp d2).1]

#print axioms margin_iff
#print axioms forced
end Edge
end Dials
