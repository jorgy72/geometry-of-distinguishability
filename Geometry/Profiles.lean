import Geometry.Atoms

namespace Simple
open Finset Twin Prices

variable {m s : ℕ} (D : Codes m)

def bright : State m s → Bool
 | .inl _ => true
 | .inr y => decide (y=top m)

def hue (k : Sparse m) : State m s → Pattern
 | .inl _ => 0
 | .inr y => shade D k y

def response (u : Bool) (p : Gate m) (x : State m s) : Bool :=
  match p with
  | .inl a => pre u (.inl a) x && bright x
  | .inr (k,t) => pre (u ^^ flip t) (.inr k) x && vis (hue D k x) t

def delta (x y z : State m s) (p : Gate m) :=
  triple (response D false p x) (response D false p y) (response D false p z) -
  triple (response D true p x) (response D true p y) (response D true p z)

theorem zeroth (k : Sparse m) (x : State m s) :
    decide (hue D k x=0) = bright x := by
  cases x <;> simp [hue,bright,shade_zero]

theorem yand (a b : Bool) : yes (a && b) = yes a * yes b := by
  cases a <;> cases b <;> decide

theorem dense_term (x y z : State m s) (a : Dense m) :
    delta D x y z (.inl a) =
      (yes (bright x)*yes (bright y)*yes (bright z))*gap x y z (.inl a) := by
  simp only [delta,response,gap,triple,yand]
  ring


theorem sparse_term (x y z : State m s) (k : Sparse m) (t : Mask) :
    delta D x y z (.inr (k,t)) =
      ((if flip t then (-1:ℤ) else 1) * yes (vis (hue D k x) t) *
        yes (vis (hue D k y) t) * yes (vis (hue D k z) t)) * gap x y z (.inr k) := by
  cases hf : flip t <;>
    simp only [delta,response,gap,triple,yand,hf,Bool.false_xor,Bool.true_xor,
      Bool.not_true,Bool.not_false,if_true,Bool.false_eq_true,if_false] <;> ring

theorem sparse_sum (x y z : State m s) (k : Sparse m) :
    ∑ t, delta D x y z (.inr (k,t)) =
      (yes (bright x)*yes (bright y)*yes (bright z))*gap x y z (.inr k) := by
  have main (a b c : Pattern) (ha : a=0 ∨ b=0 ∨ c=0) :
      (∑ t : Mask, ((if flip t then (-1:ℤ) else 1)*yes (vis a t)*yes (vis b t)*yes (vis c t))) =
      yes (decide (a=0))*yes (decide (b=0))*yes (decide (c=0)) := by
    rcases ha with e | e | e <;> subst_vars <;>
      simp only [allMask,decide_true,show yes true=1 from rfl,mul_one,one_mul,mix]
  simp only [sparse_term,← sum_mul]
  by_cases h : hue D k x = 0 ∨ hue D k y = 0 ∨ hue D k z = 0
  · rw [main _ _ _ h,zeroth,zeroth,zeroth]
  · have van : gap x y z (.inr k)=0 := by
      cases x <;> cases y <;> cases z <;> simp [hue] at h
      simp [gap,pre]
    simp [van]


def common : Plain m s → State m s → Bool
  | .inl p, .inl w => fixed w p
  | .inl _, .inr _ => true
  | .inr _, .inl _ => false
  | .inr none, .inr _ => true
  | .inr (some j), .inr y => y j

def table (u : Bool) (x : State m s) : Test m s → Bool
  | .inl p => common p x
  | .inr g => response D u g x

theorem cancellation (x y z : State m s) :
    ∑ g, delta D x y z g = 0 := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type (α₁ := Sparse m) (α₂ := Mask)]
  simp only [dense_term,sparse_sum,← mul_sum,← mul_add]
  have eq := complete_gap x y z
  rw [Fintype.sum_sum_type] at eq
  rw [eq,mul_zero]

theorem profile3 : law 3 (@table m s D false) (table D true) := by
  apply all_three
  intro x y z
  have same := cancellation D x y z
  unfold delta at same
  rw [sum_sub_distrib,sub_eq_zero] at same
  unfold t3
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type (f := fun p : Test m s =>
      triple (table D true x p) (table D true y p) (table D true z p))]
  exact congrArg (fun a => (∑ p : Plain m s, triple (common p x) (common p y) (common p z)) + a) same

#print axioms profile3
end Simple
