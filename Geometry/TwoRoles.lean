import Geometry.Factor
/-! Independent asymmetric windows, each indexed by a label. -/
open Real
noncomputable section
namespace Coedit
variable {n l : ℕ}

def single (i : Fin n) : Slot n := ⟨i.castSucc,i.succ⟩

theorem single_has {i j : Fin n} : (single i).has j ↔ i=j := by
  simp only [Slot.has,single,show i.castSucc.val=i.val from rfl,Fin.val_succ,Fin.ext_iff]
  omega

def Pos (l : ℕ) (i : Fin n) (s : ℝ) := label l i + (2+s)*mesh l
def Neg (l : ℕ) (i : Fin n) (s : ℝ) := label l i + (-2+s)*mesh l
def Band (l : ℕ) (i : Fin n) (s p q : ℝ) :=
  |p-(T+Pos l i s)| ≤ mesh l/100 ∧ |q-(-T+Neg l i s)| ≤ mesh l/100

theorem Band.fits {p q s : ℝ} {i : Fin n} (w : Band l i s p q)
    (b : |s| ≤ 1/20) : Fits l (single i) p q := by
  have a := abs_le.mp w.1
  have c := abs_le.mp w.2
  have m := (meshLaw l).1
  have k := abs_le.mp b
  have u := mul_le_mul_of_nonneg_right k.1 m.le
  have v := mul_le_mul_of_nonneg_right k.2 m.le
  unfold Pos label at a
  unfold Neg label at c
  simp only [Fits,single,Slot.hi,Slot.lo,show i.castSucc.val=i.val from rfl,Fin.val_succ,Nat.cast_succ]
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith

theorem offsets (h : n ≤ 2^l) (i : Fin n) {s : ℝ} (b : |s| ≤ 1/20) :
    |Pos l i s| ≤ 1/100000000 ∧ |Neg l i s| ≤ 1/100000000 := by
  have a := coord (le_trans (show i.val+1 ≤ n by omega) h)
  rw [Nat.cast_add,Nat.cast_one] at a
  have m := meshLaw l
  have k := abs_le.mp b
  have u := mul_le_mul_of_nonneg_right k.1 m.1.le
  have v := mul_le_mul_of_nonneg_right k.2 m.1.le
  unfold Pos Neg label
  constructor <;> apply abs_le.mpr <;> constructor <;>
    linarith [a.1,a.2,m.1,m.2.1]

theorem bandTargets (h : n ≤ 2^l) (i : Fin n) {s : ℝ} (b : |s| ≤ 1/20) :
    Duplex.Target (tanh (T+Pos l i s)) (tanh (T-Neg l i s)) := by
  have z := offsets h i b
  have r := abs_le.mp (Dials.contraction (T+Pos l i s) T)
  have u := abs_le.mp (Dials.contraction (T-Neg l i s) T)
  rw [add_sub_cancel_left] at r
  rw [show T-Neg l i s-T= -(Neg l i s) by ring,abs_neg] at u
  have j := gbounds
  unfold g at j
  unfold Duplex.Target
  refine ⟨abs_le.mpr ⟨?_,?_⟩,?_,?_⟩ <;> linarith [z.1,z.2,j.1,j.2]

def plus (p : Duplex.Point) := Duplex.h*p.1
def minus (p : Duplex.Point) := -(Duplex.h*p.2)

theorem calibrate {p : Duplex.Point} {i : Fin n} {s : ℝ}
    (h : n ≤ 2^l) (b : |s| ≤ 1/20)
    (a : Duplex.close ((19/20)^blocks l) (Duplex.mapBase p)
      (tanh (T+Pos l i s),tanh (T-Neg l i s))) :
    Band l i s (plus p) (minus p) := by
  have z := offsets h i b
  rcases a with ⟨A,B⟩
  change |tanh (Duplex.h*p.1)-tanh (T+Pos l i s)| ≤ _ at A
  change |tanh (Duplex.h*p.2)-tanh (T-Neg l i s)| ≤ _ at B
  have k := resolveFine (y:=T+Pos l i s) (by rw [add_sub_cancel_left];exact z.1) A
  have j := resolveFine (y:=T-Neg l i s) (by
    rw [show T-Neg l i s-T= -Neg l i s by ring,abs_neg]
    exact z.2) B
  refine ⟨k,?_⟩
  rw [show minus p-(-T+Neg l i s)= -(Duplex.h*p.2-(T-Neg l i s))
    by unfold minus;ring,abs_neg]
  exact j

theorem leftWin : |(-1/20:ℝ)| ≤ 1/20 := by
  rw [neg_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<1/20)]
theorem rightWin : |(1/20:ℝ)| ≤ 1/20 := by
  rw [abs_of_pos (by norm_num : (0:ℝ)<1/20)]

def Experiment (l : ℕ) (A B : Fin n → Duplex.Point)
    (W : Fin n → Fin n → List Bool) : Prop :=
  (∀ i, Band l i (-1/20) (plus (A i)) (minus (A i))) ∧
  (∀ j, Band l j (1/20) (plus (B j)) (minus (B j))) ∧
  ∀ i j, (W i j).length=28*(l+54) ∧
      Duplex.first (W i j) = A i ∧ Duplex.second (W i j) = B j

theorem twoRoles (h : n ≤ 2^l) :
    ∃ A B : Fin n → Duplex.Point, ∃ W, Experiment l A B W := by
  choose u ulen left using
    fun i : Fin n => Duplex.once (blocks l) (bandTargets h i leftWin)
  choose v vlen right using
    fun j : Fin n => Duplex.twice (blocks l) (bandTargets h j rightWin)
  choose W len hw hz using fun i j => Duplex.pairs (u i) (v j)
    ((ulen i).trans (vlen j).symm)
  refine ⟨fun i => Duplex.replay (u i) Duplex.onceStart,
    fun j => Duplex.mapBase (Duplex.replay (v j) Duplex.twiceStart),
    W, fun i => calibrate h leftWin (left i),fun j => calibrate h rightWin (right j),
    fun i j => ⟨?_,hw i j,hz i j⟩⟩
  rw [len,ulen,blocks];ring

theorem sides (w : List Bool) :
    sideA w true = plus (Duplex.first w) ∧ sideA w false = minus (Duplex.first w) ∧
    sideB w true = plus (Duplex.second w) ∧ sideB w false = minus (Duplex.second w) := by
  simp [sideA,sideB,plus,minus,Duplex.first,Duplex.second]

variable {A B : Fin n → Duplex.Point} {W : Fin n → Fin n → List Bool}

theorem Experiment.bands (e : Experiment l A B W) (i j : Fin n) :
    Fits l (single i) (sideA (W i j) true) (sideA (W i j) false) ∧
    Fits l (single j) (sideB (W i j) true) (sideB (W i j) false) := by
  have p := e.2.2 i j
  have ⟨a,b,c,d⟩ := sides (W i j)
  rw [a,b,c,d,p.2.1,p.2.2]
  exact ⟨(e.1 i).fits leftWin,(e.2.1 j).fits rightWin⟩

def live (L : Set ℝ) (A : Fin n → Duplex.Point) (i : Fin n) :=
  Uses L (plus (A i)) (minus (A i))

theorem Experiment.score (e : Experiment l A B W) (h : n ≤ 2^l)
    (i j : Fin n) (L : Set ℝ) :
    FreeHit (W i j) L ↔ live L A i ∨ live L B j := by
  have u := e.bands i j
  have p := e.2.2 i j
  have ⟨a,b,c,d⟩ := sides (W i j)
  rw [factor (u.1.near h) (u.2.near h),a,b,c,d,p.2.1,p.2.2]
  rfl
end Coedit
