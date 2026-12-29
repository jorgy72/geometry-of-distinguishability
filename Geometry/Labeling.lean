import Geometry.Calibration
/-! One universal map from arbitrary real settings to column labels. -/
namespace Mirror
noncomputable section
open Finset
variable {d n q : ℕ} {p x y z u v : ℝ} {w : List Bool}
    {R : Row d n} {j : Fin n}

def closest (d : ℕ) (y : ℝ) (j : Fin n) := ∀ k : Fin n, |y-label d j| ≤ |y-label d k|

theorem two_left (l : u < v) (t : |y-u| ≤ |y-v|) : 2*y ≤ u+v := by
  have k := abs_le.mp t
  rcases le_total y v with e|e
  · rw [abs_of_nonpos (sub_nonpos.mpr e)] at k
    linarith [k.2]
  rw [abs_of_nonneg (sub_nonneg.mpr e)] at k
  linarith [k.2]

theorem two_right (l : u < v) (t : |y-v| ≤ |y-u|) : u+v ≤ 2*y := by
  have k := abs_le.mp t
  rcases le_total y u with e|e
  · rw [abs_of_nonpos (sub_nonpos.mpr e)] at k
    linarith [k.1]
  rw [abs_of_nonneg (sub_nonneg.mpr e)] at k
  linarith [k.1]

theorem next_label (a : 0 < eta d n) {i k : Fin n} (m : i.val < k.val) :
    label d i + 8*eta d n ≤ label d k := by
  have b : (i.val:ℝ)+1 ≤ k.val := by exact_mod_cast (show i.val+1≤k.val from m)
  unfold label
  linarith [mul_le_mul_of_nonneg_right b a.le]

theorem nearest (b : 1 ≤ n) (d : ℕ) :
    ∃ f : ℝ → Fin n, ∀ x, closest d (dial d x) (f x) := by
  have g (x : ℝ) : ∃ j : Fin n, closest d (dial d x) j := by
    let y : Fin n := ⟨0,b⟩
    have a : (univ : Finset (Fin n)).Nonempty := ⟨y,mem_univ _⟩
    obtain ⟨j,_,m⟩ := exists_min_image univ (fun i : Fin n => |dial d x-label d i|) a
    exact ⟨j,fun i => m i (mem_univ _)⟩
  exact Classical.axiomOfChoice g

theorem closest_member (a : 0 < eta d n) (m : closest d y j) {i : Fin d}
    (l : low R i-eta d n/4 ≤ y) (u : y ≤ up R i+eta d n/4) :
    member R j := by
  have b : (R.left i).val < (R.right i).val := by
    by_contra! e
    have f : ((R.right i).val:ℝ) ≤ (R.left i).val := by exact_mod_cast e
    unfold low at l
    unfold up at u
    linarith [mul_le_mul_of_nonneg_right f a.le]
  refine ⟨i,?_,?_⟩
  · by_contra! e
    let k : Fin n := ⟨(R.left i).val,by omega⟩
    have p : label d j+8*eta d n ≤ label d k := next_label a (i:=j) (k:=k) e
    have g := two_left (u:=label d j) (v:=label d k) (by linarith) (m k)
    have f : low R i=label d k-eta d n := by unfold low label k; simp; ring
    linarith
  by_contra! e
  let k : Fin n := ⟨(R.right i).val-1,by omega⟩
  have p : label d k+8*eta d n ≤ label d j := next_label a (i:=k) (k:=j) (by
    unfold k; simp; omega)
  have g := two_right (u:=label d k) (v:=label d j) (by linarith) (m k)
  have w : (k.val:ℝ)+1=(R.right i).val := by
    exact_mod_cast (show k.val+1 = (R.right i).val by unfold k; simp; omega)
  have f : up R i=label d k+eta d n := by unfold up label; rw [w]; ring
  linarith

theorem clearance (a : 0 < eta d n) {i : Fin d}
    (l : (R.left i).val ≤ j.val) (r : j.val < (R.right i).val)
    (t : |y-label d j| ≤ eta d n/2) :
    low R i+eta d n/4 ≤ y ∧ y ≤ up R i-eta d n/4 := by
  have e : ((R.left i).val:ℝ) ≤ j.val := by exact_mod_cast l
  have g : (j.val:ℝ)+1 ≤ (R.right i).val := by
    exact_mod_cast (show j.val+1≤(R.right i).val from r)
  unfold label at t
  unfold low up
  exact ⟨by linarith [mul_le_mul_of_nonneg_right e a.le,(abs_le.mp t).1],
    by linarith [mul_le_mul_of_nonneg_right g a.le,(abs_le.mp t).2]⟩

#print axioms closest_member
end
end Mirror
