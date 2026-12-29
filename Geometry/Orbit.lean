import Geometry.Rectangle
import Geometry.Traps
/-!
  Common inputs attain every point of a rectangle to geometric accuracy.
  No limit exchange: bounds hold for every integer horizon.
-/
open Real
noncomputable section
namespace Duplex
abbrev Point := ℝ × ℝ

def good (p : Point) := region p.1 ∧ region p.2

def close (ε : ℝ) (x y : Point) := |x.1-y.1| ≤ ε ∧ |x.2-y.2| ≤ ε

theorem replay_append (u v : List Bool) (p : Point) :
    replay (u++v) p = replay u (replay v p) := by
  induction u with
  | nil => rfl
  | cons e w ih => rw [List.cons_append,replay,replay,ih]

theorem replay_good (u : List Bool) {p : Point} (a : good p) : good (replay u p) := by
  induction u with
  | nil => exact a
  | cons e w ih => exact ⟨in_branch e ih.1,in_branch (!e) ih.2⟩

theorem contraction_word (u : List Bool) {p q : Point}
    (a : good p) (b : good q) : close ((19/20)^u.length) (replay u p) (replay u q) := by
  induction u with
  | nil =>
    rw [replay,replay,List.length_nil,pow_zero]
    have key (x y : ℝ) (h : region x) (j : region y) : |x-y| ≤ 1 :=
      abs_le.mpr ⟨by linarith [h.1,j.2],by linarith [h.2,j.1]⟩
    exact ⟨key _ _ a.1 b.1,key _ _ a.2 b.2⟩
  | cons e w ih =>
    have x := replay_good w a
    have y := replay_good w b
    rw [List.length_cons,pow_succ']
    exact ⟨(branch_ctl e x.1 y.1).trans (mul_le_mul_of_nonneg_left ih.1 (by norm_num)),
      (branch_ctl (!e) x.2 y.2).trans (mul_le_mul_of_nonneg_left ih.2 (by norm_num))⟩

theorem arbitrary (m : ℕ) {x y : ℝ} (t : R x y) :
    ∃ (w : List Bool) (p q : ℝ), m ≤ w.length ∧ R p q ∧ replay w (p,q) = (x,y) := by
  induction m generalizing x y with
  | zero => exact ⟨[],x,y,Nat.zero_le _,t,rfl⟩
  | succ m ih =>
    obtain ⟨u,v,z,l,b,f⟩ := return_word t
    obtain ⟨w,p,q,s,c,e⟩ := ih b
    refine ⟨u++w,p,q,?_,c,by rw [replay_append,e,f]⟩
    have a := List.length_pos_iff.mpr l
    rw [List.length_append]
    omega

theorem net (m : ℕ) {x y : ℝ} (t : R x y) (p : Point) (hp : good p) :
    ∃ w : List Bool, w.length = m ∧ close ((19/20)^m) (replay w p) (x,y) := by
  obtain ⟨w,u,v,s,c,e⟩ := arbitrary m t
  have a : good (u,v) := Rbounds c
  rw [← List.take_append_drop m w,replay_append] at e
  have h : (w.take m).length = m := by simp [s]
  have r := contraction_word (w.take m) hp (replay_good (w.drop m) a)
  rw [e,h] at r
  exact ⟨_,h,r⟩

def mapBase (a : Point) := (base a.1,base a.2)
theorem good_base {x : Point} (a : good x) : good (mapBase x) :=
  ⟨in_base a.1,in_base a.2⟩

theorem close_base {x y : Point} {ε : ℝ} (a : good x) (b : good y)
    (c : close ε x y) : close ε (mapBase x) (mapBase y) := by
  have key {u v : ℝ} (s : region u) (t : region v) (w : |u-v| ≤ ε) :
      |base u-base v| ≤ ε := by linarith [base_ctl s t,abs_nonneg (u-v)]
  exact ⟨key a.1 b.1 c.1,key a.2 b.2 c.2⟩

def onceStart : Point := (tanh (1/4),tanh (1/4))
def twiceStart : Point := (1/4/h,1/4/h)

theorem once_good : good onceStart := ⟨initial.1,initial.1⟩
theorem twice_good : good twiceStart := ⟨initial.2,initial.2⟩

set_option maxHeartbeats 600000

theorem once (m : ℕ) {p q : ℝ} (t : Target p q) :
    ∃ w : List Bool, w.length=m ∧
      close ((19/20)^m) (mapBase (replay w onceStart)) (p,q) := by
  obtain ⟨x,y,r,rfl,rfl⟩ := (targets t).1
  obtain ⟨w,l,b⟩ := net m r _ once_good
  exact ⟨w,l,close_base (x:=replay w onceStart) (y:=(x,y)) (ε:=(19/20)^m)
    (replay_good w once_good) (Rbounds r) b⟩

theorem twice (m : ℕ) {p q : ℝ} (t : Target p q) :
    ∃ w : List Bool, w.length=m ∧
      close ((19/20)^m) (mapBase (mapBase (replay w twiceStart))) (p,q) := by
  obtain ⟨x,y,r,rfl,rfl⟩ := (targets t).2
  obtain ⟨w,l,b⟩ := net m r _ twice_good
  have c : good (x,y) := Rbounds r
  have a := replay_good w twice_good
  exact ⟨w,l,close_base (x:=mapBase (replay w twiceStart)) (y:=mapBase (x,y)) (ε:=(19/20)^m)
    (good_base a) (good_base c) (close_base (x:=replay w twiceStart) (y:=(x,y)) (ε:=(19/20)^m) a c b)⟩

#print axioms arbitrary
#print axioms once
#print axioms twice
end Duplex
