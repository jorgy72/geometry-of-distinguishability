import Geometry.Aims
/-! Reading after zero or one shared coordinate overwrite.
All final summands are tanh of the cyclic predecessor times H.
The order of that permutation does not affect the sum. -/
namespace Mirror
noncomputable section
open Real
variable {d n q : ℕ} {p z : ℝ} {R : Row d n} {w : List Bool}

def weight (d q : ℕ) := (1/10:ℝ)/price d q
def dial (d : ℕ) (x : ℝ) := -(1/2:ℝ)-tanh (H d*x)
abbrev Change (d : ℕ) := Option (Fin d × ℝ)
def raw (d : ℕ) (w : List Bool) : Change d → Pair
  | none => (1/2+∑ j, posLane d w j, 1/2-∑ j, negLane d w j)
  | some (i,x) => (remaining (posLane d w) i-dial d x, -remaining (negLane d w) i-dial d x)
def logit (d q : ℕ) (w : List Bool) (a : Change d) : Pair :=
  (weight d q*(raw d w a).1,weight d q*(raw d w a).2)
def correct (z : ℝ) (o : Pair) := z ≤ o.1 ∧ o.2 ≤ -z
def detect (z : ℝ) (o : Pair) := correct z o ∨ (o.1 ≤ -z ∧ z ≤ o.2)

theorem Tune.price0 (a : Tune d q p) : size d ≤ price d q := by
  have h := a.atp.size
  have m := a.square.height.1
  have t := mul_le_mul (show (1:ℝ) ≤ (d:ℝ)-1 by linarith) m
    a.square.dp.le (by linarith)
  simpa [price] using t

theorem Tune.weight0 (a : Tune d q p) :
    0 < weight d q ∧ weight d q*price d q=1/10 := by
  have h := a.square.dp.trans_le a.price0
  exact ⟨div_pos (by norm_num) h,div_mul_cancel₀ _ h.ne'⟩

theorem Tune.relative (a : Tune d q p) (b : 1 ≤ n) :
    32*eta d n ≤ size d := by
  have h : (1:ℝ) ≤ n := Nat.one_le_cast.mpr b
  have k := mul_le_mul_of_nonneg_right h (a.positive b).1.le
  linarith [(a.product b).1]

theorem Tune.threshold (a : Tune d q p) (b : 1 ≤ n)
    (e : |z-price d q| ≤ eta d n/8) : 0 < z := by
  linarith [(abs_le.mp e).1,a.relative b,a.price0,(a.positive b).1]

theorem Tune.no_write (a : Tune d q p) (b : 1 ≤ n) (r : Fits q R w)
    (e : |z-price d q| ≤ eta d n/8) :
    ¬detect z (raw d w none) := by
  have c := a.price0
  have g := a.threshold b e
  have t := (a.positive b).2.2
  obtain ⟨l,u⟩ := abs_le.mp e
  have m := r.allp
  have j := r.alln
  have v := a.square.height.2
  simp only [detect,correct,raw]
  rintro (⟨_,k⟩|⟨k,_⟩)
  · unfold price at l
    linarith
  linarith [a.square.dp]

theorem Tune.order (a : Tune d q p) (b : 1 ≤ n) (r : Fits q R w) (i : Fin d) :
    0 < remaining (posLane d w) i+remaining (negLane d w) i := by
  obtain ⟨u,v⟩ := a.ends b R
  have j := (abs_le.mp (r.upper i)).1
  have k := (abs_le.mp (r.lower i)).2
  linarith [(u i).1,(v i).2,a.relative b,a.price0,a.square.dp]

theorem Tune.oriented (a : Tune d q p) (b : 1 ≤ n) (r : Fits q R w)
    (e : |z-price d q| ≤ eta d n/8) {i : Fin d} {x : ℝ}
    (m : detect z (raw d w (some (i,x)))) :
    correct z (raw d w (some (i,x))) := by
  rcases m with t|j
  · exact t
  simp only [raw] at j
  exfalso
  linarith [j.1,j.2,a.threshold b e,a.order b r i]

theorem Tune.force (a : Tune d q p) (b : 1 ≤ n) (r : Fits q R w)
    (e : |z-price d q| ≤ eta d n/8) {i : Fin d} {x : ℝ}
    (m : detect z (raw d w (some (i,x)))) :
    low R i-eta d n/4 ≤ dial d x ∧ dial d x ≤ up R i+eta d n/4 := by
  have y := a.oriented b r e m
  simp only [correct,raw] at y
  obtain ⟨l,t⟩ := abs_le.mp e
  have v := (abs_le.mp (r.lower i)).1
  have w0 := (abs_le.mp (r.upper i)).2
  exact ⟨by linarith [y.2],by linarith [y.1]⟩

theorem fits_write (r : Fits q R w) (e : |z-price d q| ≤ eta d n/8)
    {i : Fin d} {x : ℝ} (u : low R i+eta d n/4 ≤ dial d x)
    (v : dial d x ≤ up R i-eta d n/4) :
    correct z (raw d w (some (i,x))) := by
  have g := (abs_le.mp e).2
  have h := (abs_le.mp (r.lower i)).2
  have k := (abs_le.mp (r.upper i)).1
  simp only [correct,raw]
  exact ⟨by linarith,by linarith⟩

#print axioms Tune.no_write
#print axioms Tune.force
end
end Mirror
