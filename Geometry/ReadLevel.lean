import Geometry.SlotWord
/-! One label decoder, valid even when the sign of the challenge is unknown. -/
open Real
noncomputable section
namespace Coedit
variable {n l : ℕ}

def align (r : ℝ) := if r < 0 then r + T else r - T

def Readable (l : ℕ) (x : ℝ) (i : Fin n) :=
  |align (Duplex.h*x)-label l i| ≤ 4*mesh l

open Classical in
def decode (n l : ℕ) (x : ℝ) : Option (Fin n) :=
  if h : ∃ i : Fin n, Readable l x i then some h.choose else none

theorem locate {v : ℝ} (l n : ℕ)
    (a : 4*mesh l < v) (b : v ≤ (8*(n:ℝ)+4)*mesh l) :
    ∃ i : Fin n, |v-label l i| ≤ 4*mesh l := by
  induction n with
  | zero =>
    norm_num at b
    exact False.elim ((not_lt_of_ge b) a)
  | succ n ih =>
    by_cases k : v ≤ (8*(n:ℝ)+4)*mesh l
    · obtain ⟨i,r⟩ := ih k
      exact ⟨i.castSucc,r⟩
    · refine ⟨⟨n,by omega⟩,abs_le.mpr ⟨?_,?_⟩⟩ <;>
        simp only [label,Nat.cast_succ] at * <;> linarith

theorem reading {v : ℝ} {c : Slot n} {i : Fin n}
    (left : c.lo l - mesh l ≤ v)
    (right : v ≤ c.hi l + mesh l)
    (r : |v-label l i| ≤ 4*mesh l) : c.has i := by
  have b := abs_le.mp r
  have m := (meshLaw l).1
  unfold Slot.lo at left
  unfold Slot.hi at right
  unfold label at b
  constructor
  · by_contra! bad
    have a : ((i.val:ℝ)+1) ≤ c.left.val := by exact_mod_cast (show i.val+1 ≤ c.left.val by omega)
    linarith [mul_le_mul_of_nonneg_right a m.le,b.2]
  · by_contra! bad
    have a : (c.right.val:ℝ) ≤ i.val := by exact_mod_cast bad
    linarith [mul_le_mul_of_nonneg_right a m.le,b.1]

theorem decode_success {x t : ℝ} {c : Slot n} (a : Turn t) (h : n ≤ 2^l)
    (left : c.lo l - mesh l ≤ Duplex.h*x+t)
    (right : Duplex.h*x+t ≤ c.hi l + mesh l) :
    ∃ i : Fin n, decode n l x = some i ∧ c.has i := by
  have mm := meshLaw l
  have L : 4*mesh l < Duplex.h*x+t := by
    unfold Slot.lo at left
    linarith [mm.1,mul_nonneg (Nat.cast_nonneg (α:=ℝ) c.left.val) mm.1.le]
  have R : Duplex.h*x+t ≤ (8*(n:ℝ)+4)*mesh l := by
    have v : (c.right.val:ℝ) ≤ n := by exact_mod_cast (show c.right.val ≤ n by omega)
    unfold Slot.hi at right
    linarith [mul_le_mul_of_nonneg_right v mm.1.le,mm.1]
  have eq : align (Duplex.h*x) = Duplex.h*x+t := by
    have r := (abs_le.mp (slotBounds c h).1).2
    unfold align
    rcases a with e|e
    · rw [if_pos (by unfold T at e; linarith [mm.2.1]),e]
    · rw [if_neg (by unfold T at e;linarith [mm.1]),e];ring
  have d : ∃ i : Fin n, Readable l x i := by
    obtain ⟨i,r⟩ := locate l n L R
    exact ⟨i,by unfold Readable; rwa [eq]⟩
  unfold decode
  rw [dif_pos d]
  have u := d.choose_spec
  unfold Readable at u
  rw [← eq] at left right
  exact ⟨d.choose,rfl,reading left right u⟩

def Names (l : ℕ) (i : Fin n) (x : ℝ) :=
  |Duplex.h*x+T-label l i| ≤ mesh l/10

theorem representative (l : ℕ) (i : Fin n) : ∃ x, Names l i x := by
  refine ⟨(label l i - T)/Duplex.h,?_⟩
  unfold Names
  rw [mul_div_cancel₀ _ Duplex.hp.ne',sub_add_cancel,sub_self,abs_zero]
  linarith [(meshLaw l).1]

theorem Names.small {x : ℝ} {i : Fin n} (w : Names l i x) (h : n ≤ 2^l) :
    |x| ≤ 1 := by
  have a := abs_le.mp w
  have d := labelBounds i h
  have b := (meshLaw l).2.1
  unfold T Duplex.h at a
  exact abs_le.mpr ⟨by linarith [d.1],by linarith [d.2]⟩

theorem smallH {x : ℝ} (hx : |x| ≤ 1) : Small (Duplex.h*x) := by
  rw [Small,abs_mul,abs_of_pos Duplex.hp]
  unfold Duplex.h
  linarith

theorem Fits.read {p q x z t s : ℝ} {c : Slot n}
    (r : Fits l c p q) (h : n ≤ 2^l) (tx : |x| ≤ 1)
    (tz : |z| ≤ 1) (a : Turn t) (lo : g-noise l ≤ s)
    (u : Cross s (score p (Duplex.h*x) (Duplex.h*z) t)
      (score q (Duplex.h*x) (Duplex.h*z) t)) :
    z ≠ 0 ∧ ∃ i, decode n l x = some i ∧ c.has i := by
  have v := noiseLaw l
  obtain ⟨neq,ma,mb⟩ := windowStable (r.near h) (smallH tx) (smallH tz) a
    v.1.le v.2 lo u
  unfold noise at ma mb
  refine ⟨fun w => neq (by rw [w,mul_zero]),decode_success a h ?_ ?_⟩ <;>
    linarith [abs_le.mp r.1,abs_le.mp r.2,(meshLaw l).1]

theorem Fits.supply {p q x s : ℝ} {i : Fin n} {c : Slot n}
    (r : Fits l c p q) (h : n ≤ 2^l) (w : Names l i x)
    (j : c.has i) (hi : s ≤ g+noise l) :
    s ≤ score p (Duplex.h*x) (Duplex.h*x) T ∧
      score q (Duplex.h*x) (Duplex.h*x) T ≤ -s := by
  have w₁ := abs_le.mp w
  have m := (meshLaw l).1
  apply fill (r.near h) (smallH (w.small h)) (noiseLaw l).1.le hi
  · have b : (c.left.val:ℝ) ≤ i.val := by exact_mod_cast j.1
    have a := abs_le.mp r.2
    unfold Slot.lo at a
    unfold label at w₁
    unfold noise
    linarith [mul_le_mul_of_nonneg_right b m.le]
  · have b : (i.val:ℝ)+1 ≤ c.right.val := by exact_mod_cast Nat.succ_le_of_lt j.2
    have a := abs_le.mp r.1
    unfold Slot.hi at a
    unfold label at w₁
    unfold noise
    linarith [mul_le_mul_of_nonneg_right b m.le]

end Coedit
