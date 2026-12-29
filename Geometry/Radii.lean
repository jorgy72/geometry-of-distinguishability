import Geometry.FloorArc
/-! Center and radius control in two oblique coordinates. -/
namespace Duplex

structure Cell where
  p : ℕ
  q : ℕ
  u : ℕ
  v : ℕ

def spread (b : Cell) :=
  (3*((b.p-b.q)+(b.q-b.p)+2*b.u+2*b.v)+9)/10

def widen (a b c : ℕ) :=
  (1055*a*Q+1000*b*c)/(1000*Q)+201

def stepBox (b : Cell) (d : ℕ) : Cell :=
  ⟨undo b.p d, undo b.q (2000000000-d),widen b.u b.v (spread b),widen b.v b.u (spread b)⟩

def bounded (b : Cell) : Bool :=
  decide (220000000000+b.u+b.v ≤ b.p ∧ b.p+b.u+b.v ≤ 260000000000 ∧
    220000000000+b.u+b.v ≤ b.q ∧ b.q+b.u+b.v ≤ 260000000000)

noncomputable section
def Represents (b : Cell) (x y : ℝ) :=
  |((x-code b.p)-(y-code b.q))/2| ≤ code b.u ∧
  |((x-code b.p)+(y-code b.q))/2| ≤ code b.v

theorem nonneg (y : ℕ) : 0 ≤ code y := by unfold code; positivity

theorem spread_bound (b : Cell) :
    3/10 * (|code b.p-code b.q|+2*code b.u+2*code b.v) ≤ code (spread b) := by
  have t : 3*((b.p-b.q)+(b.q-b.p)+2*b.u+2*b.v) ≤ 10*spread b := by
    unfold spread
    omega
  have m : |code b.p-code b.q| = code ((b.p-b.q)+(b.q-b.p)) := by
    unfold code
    rcases le_total b.p b.q with u|u
    · rw [Nat.sub_eq_zero_of_le u,zero_add,Nat.cast_sub u]
      have z : (b.p:ℝ) ≤ (b.q:ℝ) := by exact_mod_cast u
      rw [abs_of_nonpos (by linarith)]
      ring
    · rw [Nat.sub_eq_zero_of_le u,add_zero,Nat.cast_sub u]
      have z : (b.q:ℝ) ≤ (b.p:ℝ) := by exact_mod_cast u
      rw [abs_of_nonneg (by linarith)]
      ring
  rw [m]
  have t' : (3:ℝ)*(((b.p-b.q)+(b.q-b.p):ℕ):ℝ)+3*(2*(b.u:ℝ)+2*(b.v:ℝ)) ≤
      10*(spread b:ℝ) := by
    rw [← mul_add]
    exact_mod_cast (by simpa [Nat.add_assoc] using t :
      3*((b.p-b.q)+(b.q-b.p)+(2*b.u+2*b.v)) ≤ 10*spread b)
  unfold code
  linarith

theorem widen_bound (a b c : ℕ) :
    1055/1000*code a + code b * code c + 200/10^12 ≤ code (widen a b c) := by
  have q := (div_floor (1055*a*Q+1000*b*c) (1000*Q) (by unfold Q; positivity)).2
  unfold widen code Q at *
  rw [Nat.cast_add]
  push_cast at *
  linarith

theorem represented_bounds {b : Cell} {x y : ℝ}
    (hb : bounded b = true) (r : Represents b x y) :
    region (code b.p) ∧ region (code b.q) ∧ region x ∧ region y ∧
    |x-code b.p| ≤ code b.u+code b.v ∧ |y-code b.q| ≤ code b.u+code b.v := by
  simp only [bounded,decide_eq_true_eq] at hb
  obtain ⟨e,f,g,h⟩ := hb
  have u := nonneg b.u
  have v := nonneg b.v
  have m := abs_le.mp r.1
  have n := abs_le.mp r.2
  have x0 := Nat.cast_le (α:=ℝ) |>.mpr e
  have x1 := Nat.cast_le (α:=ℝ) |>.mpr f
  have y0 := Nat.cast_le (α:=ℝ) |>.mpr g
  have y1 := Nat.cast_le (α:=ℝ) |>.mpr h
  simp only [region,code,abs_le] at *
  push_cast at *
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,
    ⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,
    ⟨by linarith,by linarith⟩⟩

theorem rad_arg {a b u v d t X Y e k : ℝ}
    (s : |(a+b)/2| ≤ 1055/1000) (p : |(a-b)/2| ≤ d)
    (m : |(X-Y)/2| ≤ u) (n : |(X+Y)/2| ≤ v)
    (c : |e| ≤ t) (f : |k| ≤ t) :
    |((a*X+e)-(b*Y+k))/2| ≤ 1055/1000*u + v*d + t := by
  have e1 : |(a+b)/2*((X-Y)/2)| ≤ 1055/1000*u := by
    rw [abs_mul]
    exact mul_le_mul s m (abs_nonneg _) (by norm_num)
  have e2 : |(X+Y)/2*((a-b)/2)| ≤ v*d := by
    rw [abs_mul]
    exact mul_le_mul n p (abs_nonneg _) ((abs_nonneg _).trans n)
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp e1,abs_le.mp e2,abs_le.mp c,abs_le.mp f]

theorem enclosure {b : Cell} {x y : ℝ} {d : ℕ} (hd : d ≤ 2000000000)
    (hb : bounded b = true) (r : Represents b x y) :
    Represents (stepBox b d) (invStep (shift d) x) (invStep (shift (2000000000-d)) y) := by
  obtain ⟨hp,hq,hx,hy,x0,y0⟩ := represented_bounds hb r
  obtain ⟨l,rl,ul,el⟩ := secant hx hp (shift d)
  obtain ⟨j,rj,uj,ej⟩ := secant hy hq (shift (2000000000-d))
  have l0 := slope_bounds rl
  have j0 := slope_bounds rj
  have ss : |(slope l+slope j)/2| ≤ 1055/1000 :=
    abs_le.mpr ⟨by linarith,by linarith⟩
  have rr : |l-j| ≤ |code b.p-code b.q|+2*code b.u+2*code b.v := by
    rw [abs_le]
    constructor <;> linarith [abs_le.mp (ul.trans x0),abs_le.mp (uj.trans y0),
      le_abs_self (code b.p-code b.q),neg_le_abs (code b.p-code b.q)]
  have pp : |(slope l-slope j)/2| ≤ code (spread b) := by
    rw [abs_div,abs_of_pos (show (0:ℝ)<2 by norm_num)]
    linarith only [rr,slope_change rl rj,spread_bound b]
  have q := inv_bound hp hd
  have z := inv_bound hq (d:=2000000000-d) (by omega)
  have p1 := (rad_arg ss pp r.1 r.2 q z).trans (widen_bound b.u b.v (spread b))
  have g1 : |((x-code b.p) - -(y-code b.q))/2| ≤ code b.v := by
    rw [sub_neg_eq_add]
    exact r.2
  have g2 : |((x-code b.p) + -(y-code b.q))/2| ≤ code b.u := r.1
  have g3 := (rad_arg ss pp g1 g2 q (show |-(invStep (shift (2000000000-d)) (code b.q)-code (undo b.q (2000000000-d)))| ≤ 200/10^12 by rw [abs_neg]; exact z)).trans
    (widen_bound b.v b.u (spread b))
  simp only [Represents,stepBox]
  rw [← el,← ej] at p1
  rw [mul_neg,← el,← ej] at g3
  constructor
  · convert p1 using 3; ring
  · convert g3 using 3; ring

end
end Duplex
