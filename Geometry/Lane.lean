import Geometry.Tune
/-! Each lane has its own number of undriven steps before readout. The
same target square is available in every lane. -/
namespace Mirror
noncomputable section
open Set
variable {p A e D G x y t h : ℝ} {d q n : ℕ}

def off (A e t : ℝ) := 1-A*e^2*t
def undriven (h p : ℝ) (n : ℕ) (x : ℝ) := p*((base h p)^[n] x)

theorem Square.small (s : Square p A e D G) (l : 31 ≤ t) (u : t ≤ 39) :
    basin (off A e t) ∧ off A e t ≤ 1 := by
  have j := mul_le_mul (thin s.cb s.drive) u (by linarith) (by norm_num)
  have a : 0 < A := by linarith [s.ca]
  have b : 0 < t := by linarith
  have v : 0 ≤ A*e^2*t := by positivity
  unfold off
  exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,by linarith⟩

theorem Square.readable (s : Square p A e D G) (m : |x-G| ≤ D) :
    p-37*reach p A e ≤ x ∧ x ≤ p-33*reach p A e := by
  obtain ⟨l,u⟩ := abs_le.mp m
  obtain ⟨i,j⟩ := abs_le.mp s.read
  constructor <;> linarith [s.strength,s.dp]

theorem Square.tail (s : Square p A e D G) (a : Anchor (d:ℝ) h p)
    (k : n ≤ d+1) (l : 31 ≤ t) (u : t ≤ 39) :
    p-reach p A e*t ≤ undriven h p n (off A e t) ∧
    undriven h p n (off A e t) ≤ p-(96/100)*reach p A e*t := by
  obtain ⟨b,g⟩ := s.small l u
  obtain ⟨m,w⟩ := a.it_sec n b center g
  rw [a.it_fix] at m w
  obtain ⟨i,j⟩ := a.tail k
  have v := mul_le_mul_of_nonneg_right i (sub_nonneg.mpr g)
  have z := mul_le_mul_of_nonneg_right j (sub_nonneg.mpr g)
  have f := mul_le_mul_of_nonneg_left (v.trans m) s.pp.le
  have r := mul_le_mul_of_nonneg_left (w.trans z) s.pp.le
  unfold undriven reach
  unfold off at f r ⊢
  constructor <;> linarith

theorem Square.shoot (s : Square p A e D G) (a : Anchor (d:ℝ) h p)
    (k : n ≤ d+1) (m : |x-G| ≤ D) :
    ∃ t ∈ Icc (31:ℝ) 39, undriven h p n (off A e t) = x := by
  obtain ⟨i,j⟩ := s.readable m
  have r := s.room
  have l := (s.tail a k (t:=31) (by norm_num) (by norm_num)).1
  have u := (s.tail a k (t:=39) (by norm_num) (by norm_num)).2
  have c : Continuous (fun t => undriven h p n (off A e t)) :=
    continuous_const.mul ((a.cont.iterate n).comp
      (continuous_const.sub (continuous_const.mul continuous_id')))
  exact intermediate_value_Icc' (show (31:ℝ) ≤ 39 by norm_num) c.continuousOn
    (show x ∈ Icc _ _ from ⟨by linarith,by linarith⟩)

theorem Square.pair (s : Square p A e D G) (a : Anchor (d:ℝ) h p)
    (k : n ≤ d+1) (m : |x-G| ≤ D) (w : |y-G| ≤ D) :
    ∃ u v, box u v ∧ undriven h p n (enc A e u v).1 = x ∧
      undriven h p n (enc A e u v).2 = y := by
  obtain ⟨t,b,g⟩ := s.shoot a k m
  obtain ⟨z,c,l⟩ := s.shoot a k w
  let u := A*e*(z-t)/2
  let v := (t+z)/2
  have i := mul_le_mul s.cb s.drive.hi s.drive.pos.le (by norm_num)
  have j : |z-t| ≤ 8 := abs_le.mpr ⟨by linarith [b.2,c.1],by linarith [c.2,b.1]⟩
  have a0 : 0 < A := by linarith [s.ca]
  have k0 : |u| ≤ 2 := by
    unfold u
    rw [abs_div,abs_mul,abs_of_pos (mul_pos a0 s.drive.pos),abs_of_pos (two_pos : (0:ℝ)<2)]
    linarith [mul_le_mul i j (abs_nonneg _) (by norm_num)]
  have e1 : (enc A e u v).1 = off A e t := by simp only [enc,u,v,off]; ring
  have e2 : (enc A e u v).2 = off A e z := by simp only [enc,u,v,off]; ring
  exact ⟨u,v,⟨k0,by unfold v;linarith [b.1,c.1],by unfold v;linarith [b.2,c.2]⟩,
    by rw [e1,g],by rw [e2,l]⟩

#print axioms Square.pair
end
end Mirror
