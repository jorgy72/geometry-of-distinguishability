import Geometry.SecureWindow
import Geometry.Register
/-! Turning two integer slots into the two endpoint pairs in one shared word. -/
open Real
noncomputable section
namespace Coedit
variable {n l : ℕ}

structure Slot (n : ℕ) where
  left : Fin (n+1)
  right : Fin (n+1)

def Slot.has (c : Slot n) (i : Fin n) := c.left.val ≤ i.val ∧ i.val < c.right.val
def mesh (l : ℕ) := (1:ℝ)/(10000000000*2^l)
def noise (l : ℕ) := mesh l/100000
def blocks (l : ℕ) := 14*(l+54)
def label (l : ℕ) (i : Fin n) := (8*((i.val:ℝ)+1))*mesh l
def Slot.lo (c : Slot n) (l : ℕ) := (8*(c.left.val:ℝ)+6)*mesh l
def Slot.hi (c : Slot n) (l : ℕ) := (8*(c.right.val:ℝ)+2)*mesh l

def Fits (l : ℕ) (c : Slot n) (p q : ℝ) :=
  |p-(T+c.hi l)| ≤ mesh l/10 ∧ |q-(-T+c.lo l)| ≤ mesh l/10

theorem meshLaw (l : ℕ) : 0 < mesh l ∧ mesh l ≤ 1/10000000000 ∧
    (2:ℝ)^l*mesh l=1/10000000000 := by
  unfold mesh
  refine ⟨by positivity,one_div_le_one_div_of_le (by norm_num) ?_,?_⟩
  · linarith [one_le_pow₀ (show (1:ℝ)≤2 by norm_num) (n:=l)]
  · field_simp;ring

theorem noiseLaw (l : ℕ) : 0 < noise l ∧ noise l ≤ 1/1000000 := by
  unfold noise
  have ⟨a,b,_⟩ := meshLaw l
  constructor <;> linarith

theorem blocksLaw (l : ℕ) : (19/20:ℝ)^(blocks l) ≤ noise l := by
  have a : (19/20:ℝ)^14 ≤ 1/2 := by norm_num
  unfold blocks noise mesh
  rw [pow_mul]
  refine (pow_le_pow_left₀ (by positivity) a (l+54)).trans ?_
  rw [one_div,inv_pow,pow_add]
  have : 0 < (2:ℝ)^l := by positivity
  field_simp
  norm_num
  linarith only [inv_pos.mpr this]

theorem coord {j : ℕ} (h : j ≤ 2^l) :
    0 ≤ (j:ℝ)*mesh l ∧ (j:ℝ)*mesh l ≤ 1/10000000000 := by
  have a : (j:ℝ) ≤ 2^l := by exact_mod_cast h
  have b := meshLaw l
  exact ⟨mul_nonneg (Nat.cast_nonneg _) b.1.le,
    (mul_le_mul_of_nonneg_right a b.1.le).trans b.2.2.le⟩

theorem slotBounds (c : Slot n) (h : n ≤ 2^l) :
    |c.hi l| ≤ 1/100000000 ∧ |c.lo l| ≤ 1/100000000 := by
  have a := coord (le_trans (show c.left.val ≤ n by omega) h)
  have b := coord (le_trans (show c.right.val ≤ n by omega) h)
  have d := meshLaw l
  unfold Slot.hi Slot.lo
  constructor <;> apply abs_le.mpr <;> constructor <;>
    linarith [a.1,a.2,b.1,b.2,d.1,d.2.1]

theorem labelBounds (i : Fin n) (h : n ≤ 2^l) :
    0 ≤ label l i ∧ label l i ≤ 1/100000000 := by
  have a := coord (le_trans (show i.val+1 ≤ n by omega) h)
  rw [Nat.cast_add,Nat.cast_one] at a
  unfold label
  constructor <;> linarith [a.1,a.2]

theorem Fits.near {c : Slot n} {p q : ℝ} (r : Fits l c p q) (h : n ≤ 2^l) :
    NearT p q := by
  have b := slotBounds c h
  have d := (meshLaw l).2.1
  constructor <;> apply abs_le.mpr <;> constructor <;>
    linarith [abs_le.mp r.1,abs_le.mp r.2,abs_le.mp b.1,abs_le.mp b.2]

theorem targets (c : Slot n) (h : n ≤ 2^l) :
    Duplex.Target (tanh (T+c.hi l)) (tanh (T-c.lo l)) := by
  have b := slotBounds c h
  have r := abs_le.mp (Dials.contraction (T+c.hi l) T)
  have s := abs_le.mp (Dials.contraction (T-c.lo l) T)
  rw [add_sub_cancel_left] at r
  rw [show T-c.lo l-T= -(c.lo l) by ring,abs_neg] at s
  have j := gbounds
  unfold g at j
  unfold Duplex.Target
  refine ⟨abs_le.mpr ⟨?_,?_⟩,?_,?_⟩ <;> linarith [b.1,b.2,j.1,j.2]

theorem resolveFine {x y : ℝ} (b : |y-T| ≤ 1/100000000)
    (c : |tanh x-tanh y| ≤ (19/20:ℝ)^blocks l) :
    |x-y| ≤ mesh l/100 := by
  have e := blocksLaw l
  have d := noiseLaw l
  have v := abs_le.mp (Dials.contraction y T)
  have g0 := gbounds
  unfold g at g0
  have r := abs_le.mp c
  have u : 6/10 ≤ tanh 1 := by
    have pos := Dials.tanh_pos (x:=1) (by norm_num)
    nlinarith [Dials.tanh_square_lower 1]
  have a : -1 ≤ x := Dials.increasing.le_iff_le.mp (by
    rw [tanh_neg];linarith [g0.1,d.2])
  have t : x ≤ 1 := Dials.increasing.le_iff_le.mp (by linarith [g0.2,d.2])
  have k : |x| ≤ 3 := abs_le.mpr ⟨by linarith,by linarith⟩
  have j : |y| ≤ 3 := by
    have z := abs_le.mp b
    unfold T at z
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have yx := robust k j d.1.le (by linarith)
  have xy := robust j k d.1.le (by linarith)
  unfold noise at xy yx
  exact abs_le.mpr ⟨by linarith [d.1,(meshLaw l).1],by linarith [(meshLaw l).1]⟩

theorem resolve {x y : ℝ} (b : |y-T| ≤ 1/100000000)
    (c : |tanh x-tanh y| ≤ (19/20:ℝ)^blocks l) :
    |x-y| ≤ mesh l/10 := by
  linarith [resolveFine b c,(meshLaw l).1]

theorem realize {c : Slot n} {p q : ℝ} (h : n ≤ 2^l)
    (a : Duplex.close ((19/20)^blocks l) (Duplex.mapBase (p,-q))
      (tanh (T+c.hi l),tanh (T-c.lo l))) :
    Fits l c (Duplex.h*p) (Duplex.h*q) := by
  have d := slotBounds c h
  rcases a with ⟨A,B⟩
  change |tanh (Duplex.h*p)-tanh (T+c.hi l)| ≤ _ at A
  change |tanh (Duplex.h*(-q))-tanh (T-c.lo l)| ≤ _ at B
  have i := resolve (y:=T+c.hi l) (by rw [add_sub_cancel_left];exact d.1) A
  have j := resolve (y:=T-c.lo l) (by
    rw [show T-c.lo l-T= -c.lo l by ring,abs_neg]
    exact d.2) B
  refine ⟨i,?_⟩
  rw [show Duplex.h*q-(-T+c.lo l) = -(Duplex.h*(-q)-(T-c.lo l)) by ring,abs_neg]
  exact j

def sideA (w : List Bool) (c : Bool) := Duplex.h * (Duplex.run w c).1
def sideB (w : List Bool) (c : Bool) := Duplex.h * (Duplex.run w c).2

theorem words (a b : Slot n) (h : n ≤ 2^l) :
    ∃ w : List Bool, w.length = 2*blocks l ∧
      Fits l a (sideA w true) (sideA w false) ∧
      Fits l b (sideB w true) (sideB w false) := by
  obtain ⟨w,L,r,s⟩ := Duplex.paired_control (blocks l) (targets a h) (targets b h)
  exact ⟨w,L,realize h r,realize h s⟩
end Coedit
