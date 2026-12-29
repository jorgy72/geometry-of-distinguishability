import Geometry.LeaveOut
/-! Signed endpoints of the intended dial intervals. Empty or reversed
intervals are allowed. -/
namespace Mirror
noncomputable section
open Finset
variable {d n q l : ℕ} {p : ℝ}

structure Row (d n : ℕ) where
  left : Fin d → Fin (n+1)
  right : Fin d → Fin (n+1)
def member (R : Row d n) (j : Fin n) :=
  ∃ i : Fin d, (R.left i).val ≤ j.val ∧ j.val < (R.right i).val
def low (R : Row d n) (i : Fin d) :=
  (8*((R.left i).val:ℝ)+7)*eta d n
def up (R : Row d n) (i : Fin d) :=
  (8*((R.right i).val:ℝ)+1)*eta d n
def label (d : ℕ) (j : Fin n) := (8*((j.val:ℝ)+1))*eta d n
def price (d q : ℕ) := ((d:ℝ)-1)*gap d q
def posLane (d : ℕ) (w : List Bool) (i : Fin d) := (naturalPair d w i).1
def negLane (d : ℕ) (w : List Bool) (i : Fin d) := (naturalPair d w i).2

structure Fits (q : ℕ) (R : Row d n) (w : List Bool) : Prop where
  upper : ∀ i : Fin d, |remaining (posLane d w) i - price d q - up R i| ≤ eta d n/8
  lower : ∀ i : Fin d, |price d q - remaining (negLane d w) i - low R i| ≤ eta d n/8
  allp : price d q-eta d n/16 ≤ ∑ i, posLane d w i
  alln : (∑ i, negLane d w i) ≤ (d:ℝ)*gap d q+eta d n/16

theorem Tune.ends (a : Tune d q p) (b : 1 ≤ n) (R : Row d n) :
    bounded (size d) (up R) ∧ bounded (size d) (low R) := by
  have i := (a.positive b).1
  have m := (a.product b).1
  have h : (1:ℝ) ≤ n := Nat.one_le_cast.mpr b
  have g (j : Fin (n+1)) : (j.val:ℝ) ≤ n := by exact_mod_cast (show j.val ≤ n by omega)
  constructor
  · intro j
    have t := mul_le_mul_of_nonneg_right (show (8:ℝ)*(R.right j).val+1 ≤ 16*n by
      linarith [g (R.right j)]) i.le
    unfold up
    exact ⟨by positivity,by linarith⟩
  intro j
  have t := mul_le_mul_of_nonneg_right (show (8:ℝ)*(R.left j).val+7 ≤ 16*n by
    linarith [g (R.left j)]) i.le
  unfold low
  exact ⟨by positivity,by linarith⟩

theorem Tune.fits (a : Tune d q p) (b : 1 ≤ n) (m : n*d ≤ 2^l) (R : Row d n) :
    ∃ w : List Bool, w.length=d*(turns l+1) ∧ Fits q R w := by
  let X : Fin d → ℝ := fun i => gap d q + offset (up R) i
  let Y : Fin d → ℝ := fun i => gap d q - offset (low R) i
  obtain ⟨u,v⟩ := a.ends b R
  obtain ⟨w,t,r⟩ := a.fill X Y (fun i => (placed a.width a.square.dp u i).1)
    (fun i => (placed a.width a.square.dp v i).2) (turns l)
  have h : ∀ i, |posLane d w i-X i| ≤ tol d n :=
    fun i => (r i).1.trans (a.budget b m)
  have j : ∀ i, |negLane d w i-Y i| ≤ tol d n :=
    fun i => (r i).2.trans (a.budget b m)
  have c := (a.product b).2
  refine ⟨w,t,?_,?_,?_,?_⟩
  · intro i
    have e := omitted_error a.width h i
    rw [show remaining X i = price d q+up R i from remaining_up a.width _ _ _,c] at e
    rwa [sub_add_eq_sub_sub,show 2*(eta d n/16)=eta d n/8 by ring] at e
  · intro i
    have e := omitted_error a.width j i
    rw [show remaining Y i = price d q-low R i from remaining_down a.width _ _ _,c] at e
    rw [show price d q-remaining (negLane d w) i-low R i =
      - (remaining (negLane d w) i-(price d q-low R i)) by ring,abs_neg]
    linarith
  · have e := (abs_le.mp (total_error h)).1
    have X0 : (∑ i, X i) = (d:ℝ)*gap d q + avg (up R) := by
      simp [X,sum_add_distrib,avg_sum a.width]
    unfold price
    linarith [(avg_bounds a.width a.square.dp u).1,a.square.height.1,a.square.dp]
  have e := (abs_le.mp (total_error j)).2
  have Y0 : (∑ i, Y i) = (d:ℝ)*gap d q - avg (low R) := by
    simp [Y,sum_sub_distrib,avg_sum a.width]
  linarith [(avg_bounds a.width a.square.dp v).1]

#print axioms Tune.fits
end
end Mirror
