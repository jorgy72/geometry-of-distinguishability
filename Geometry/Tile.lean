import Geometry.Radii
/-! Word certificates for the common-drive planar system. Newest symbol first. -/
open Real
namespace Duplex

def posD (e : Bool) := if e then 2000000000 else 0
def reverseCell (b : Cell) (e : Bool) := stepBox (stepBox b (posD e)) 1000000000

def inside (b : Cell) : Bool :=
  decide (b.p+2*b.u ≤ b.q + 2400000000 ∧ b.q+2*b.u ≤ b.p + 2400000000 ∧
    481218000000+2*b.v ≤ b.p + b.q ∧ b.p+b.q+2*b.v ≤ 481238000000)

def certified (b : Cell) : List Bool → Bool
  | [] => inside b
  | e::w => bounded b && bounded (stepBox b (posD e)) && certified (reverseCell b e) w

def goals : Cell := ⟨240614500000,240614500000,500000000,500000⟩

noncomputable section
def R (p q : ℝ) :=
  |(p-q)/2| ≤ 1200/1000000 ∧ 240609/1000000 ≤ (p+q)/2 ∧ (p+q)/2 ≤ 240619/1000000

def Target (p q : ℝ) :=
  |(p-q)/2| ≤ 500/1000000 ∧ 240614/1000000 ≤ (p+q)/2 ∧ (p+q)/2 ≤ 240615/1000000

def σ (e : Bool) : ℝ := if e then 1/1000 else -1/1000
def base (x : ℝ) := tanh (h*x)
def branch (e : Bool) (x : ℝ) := tanh (h*base x+σ e)
def replay : List Bool → ℝ × ℝ → ℝ × ℝ
  | [], p => p
  | e::w, p => (branch e (replay w p).1, branch (!e) (replay w p).2)

theorem Rbounds {p q : ℝ} (b : R p q) : region p ∧ region q := by
  obtain ⟨a,l,r⟩ := b
  have m := abs_le.mp a
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem inside_R {b : Cell} (hb : inside b = true) {x y : ℝ}
    (r : Represents b x y) : R x y := by
  simp only [inside,decide_eq_true_eq] at hb
  obtain ⟨a,c,d,e⟩ := hb
  have aa := Nat.cast_le (α:=ℝ) |>.mpr a
  have cc := Nat.cast_le (α:=ℝ) |>.mpr c
  have dd := Nat.cast_le (α:=ℝ) |>.mpr d
  have ee := Nat.cast_le (α:=ℝ) |>.mpr e
  have m := abs_le.mp r.1
  have n := abs_le.mp r.2
  unfold code at m n
  push_cast at aa cc dd ee
  exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,by linarith,by linarith⟩

theorem forward {x : ℝ} (r : region x) (s : ℝ) :
    tanh (h*invStep s x+s) = x := by
  rw [invStep,mul_div_cancel₀ _ hp.ne',sub_add_cancel]
  exact cancel (by linarith [r.1]) (by linarith [r.2])

theorem free_step {b : Cell} {x y : ℝ}
    (hb : bounded b = true) (r : Represents b x y) :
    ∃ p q, Represents (stepBox b 1000000000) p q ∧ base p=x ∧ base q=y := by
  have a := enclosure (d:=1000000000) (by decide) hb r
  obtain ⟨_,_,u,v,_⟩ := represented_bounds hb r
  have b1 : shift 1000000000=0 := by norm_num [shift,code]
  have b2 : 2000000000-1000000000=(1000000000:ℕ) := by decide
  rw [b2,b1] at a
  exact ⟨_,_,a,by simpa only [base,add_zero] using forward u 0,
    by simpa only [base,add_zero] using forward v 0⟩

theorem one_step (e : Bool) {b : Cell} {x y : ℝ}
    (hb : bounded b = true) (ht : bounded (stepBox b (posD e)) = true)
    (r : Represents b x y) :
    ∃ p q, Represents (reverseCell b e) p q ∧ branch e p=x ∧ branch (!e) q=y := by
  have a := enclosure (d:=posD e) (by cases e <;> decide) hb r
  obtain ⟨_,_,u,v,_⟩ := represented_bounds hb r
  have b1 : shift (posD e)=σ e := by cases e <;> norm_num [posD,shift,code,σ]
  have b2 : shift (2000000000-posD e)=σ (!e) := by cases e <;> norm_num [posD,shift,code,σ]
  rw [b1,b2] at a
  obtain ⟨p,q,z,s,t⟩ := free_step ht a
  exact ⟨p,q,z,by rw [branch,s,forward u],by rw [branch,t,forward v]⟩

theorem certified_sound (w : List Bool) {b : Cell} (c : certified b w = true)
    {x y : ℝ} (r : Represents b x y) :
    ∃ p q, R p q ∧ replay w (p,q) = (x,y) := by
  induction w generalizing b x y with
  | nil => exact ⟨x,y,inside_R c r,rfl⟩
  | cons e w ih =>
    simp only [certified,Bool.and_eq_true] at c
    obtain ⟨p,q,a,u,v⟩ := one_step e c.1.1 c.1.2 r
    obtain ⟨s,t,d,z⟩ := ih c.2 a
    exact ⟨s,t,d,by rw [replay,z]; exact Prod.ext u v⟩

theorem targets {p q : ℝ} (z : Target p q) :
    (∃ x y, R x y ∧ base x=p ∧ base y=q) ∧
    (∃ x y, R x y ∧ base (base x)=p ∧ base (base y)=q) := by
  have a : Represents goals p q := by
    obtain ⟨u,v,w⟩ := z
    have q := abs_le.mp u
    simp only [Represents,goals,code,abs_le]
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith
  obtain ⟨x,y,r,f,g⟩ := free_step (by decide) a
  obtain ⟨s,t,b,i,j⟩ := free_step (by decide) r
  exact ⟨⟨x,y,inside_R (by decide) r,f,g⟩,s,t,inside_R (by decide) b,by rw [i,f],by rw [j,g]⟩

#print axioms targets
end
end Duplex
