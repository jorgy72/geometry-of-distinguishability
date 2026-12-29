import Geometry.Cancellation

/-! The named joint laws of the rows. -/
namespace Twenty
open Finset Twin Prices

section
variable {R C : Type} [Fintype C]

def dot (u v : C → Bool) : ℤ := ∑ i, yes (u i)*yes (v i)

theorem diag (u : C → Bool) : dot u u = ∑ i, yes (u i) := by simp [dot,ysquare]

theorem padded {u v u' v' : C → Bool}
    (a : dot u u = dot u' u') (b : dot v v = dot v' v') (e : dot u v = dot u' v')
    (c d : Bool) :
    dot (fun i => u i ^^ c) (fun i => v i ^^ d) =
    dot (fun i => u' i ^^ c) (fun i => v' i ^^ d) := by
  rw [diag,diag] at a b
  unfold dot at *
  cases c <;> cases d <;>
    simp only [Bool.xor_false,Bool.xor_true,yoff,mul_sub,sub_mul,one_mul,mul_one,
      sum_sub_distrib,e,a,b]

theorem gram {A B : R → C → Bool} (h : ∀ i j, dot (A i) (A j) = dot (B i) (B j)) :
    law 2 A B := by
  intro x y
  have count_eq (T : R → C → Bool) :
      ((#{c | (fun i => T (x i) c) = y} : ℕ) : ℤ) =
      dot (fun i => T (x 0) i ^^ !y 0) (fun i => T (x 1) i ^^ !y 1) := by
    rw [card_filter,Nat.cast_sum]
    refine sum_congr rfl fun c _ => ?_
    have two : (fun i => T (x i) c) = y ↔ (T (x 0) c = y 0 ∧ T (x 1) c = y 1) := by
      refine ⟨fun e => ⟨congrFun e 0,congrFun e 1⟩,fun e => ?_⟩
      funext i; fin_cases i
      · exact e.1
      · exact e.2
    simp only [two]
    cases T (x 0) c <;> cases T (x 1) c <;> cases y 0 <;> cases y 1 <;> decide
  apply Int.ofNat_inj.mp
  rw [count_eq,count_eq]
  exact padded (h _ _) (h _ _) (h _ _) _ _
end

def Rweight (d : Design) (w : W) (g : Gate) : ℤ :=
  match name w with
  | none => yes (mark d (address w) g)
  | some x => yes (support x g)

def Rhit (w : W) (j : Chan) (s : Bool) : ℤ :=
  match name w with
  | none => 1
  | some _ => yes (live j s (address w))

def principal (d : Design) (b : Bool) (j : Chan) (w : W) (g : Gate) :=
  raw d b (address w) j g (name w)

theorem raw_expand (d : Design) (b : Bool) (j : Chan) (w : W) (g : Gate) :
    yes (principal d b j w g) = Rhit w j (b ^^ side g) * Rweight d w g := by
  unfold principal Rhit Rweight
  cases name w <;> simp [raw,yand]

theorem main_term (d : Design) (j : Chan) (u v : W) :
    dot (principal d false j u) (principal d false j v) =
    dot (principal d true j u) (principal d true j v) := by
  let B := Rhit u j false * Rhit v j false - Rhit u j true * Rhit v j true
  have formula (g : Gate) :
      yes (principal d false j u g)*yes (principal d false j v g) -
        yes (principal d true j u g)*yes (principal d true j v g) =
      B * (sgn (side g) * (Rweight d u g*Rweight d v g)) := by
    simp only [raw_expand,B]
    cases side g <;> simp [sgn] <;> ring
  unfold dot
  apply sub_eq_zero.mp
  rw [← sum_sub_distrib]
  simp only [formula,← mul_sum]
  unfold B Rhit Rweight
  cases name u with
  | none =>
    cases name v with
    | none => simp
    | some y =>
      rw [show ∑ g, sgn (side g) * (yes (mark d (address u) g) * yes (support y g)) = 0 from
        by simpa only [mul_comm (yes (mark d (address u) _))] using with_marker d (address u) y]
      simp
  | some x =>
    cases name v with
    | none => rw [with_marker,mul_zero]
    | some y => rw [without_marker d,mul_zero]

def one_channel (d : Design) (b : Bool) (j : Chan) (w : W) (g : Gate) :=
  table d b w (wire j g)

set_option maxRecDepth 4096 in
theorem row_gram (d : Design) (u v : W) :
    dot (table d false u) (table d false v) =
    dot (table d true u) (table d true v) := by
  unfold dot
  conv_lhs => rw [Fintype.sum_sum_type,Fintype.sum_option,Fintype.sum_prod_type]
  conv_rhs => rw [Fintype.sum_sum_type,Fintype.sum_option,Fintype.sum_prod_type]
  refine congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) rfl ?_)
  refine sum_congr rfl fun j _ => ?_
  change dot (one_channel d false j u) (one_channel d false j v) =
    dot (one_channel d true j u) (one_channel d true j v)
  exact padded (main_term d j u u) (main_term d j v v) (main_term d j u v) (pad u) (pad v)

theorem rows (d : Design) : law 2 (table d false) (table d true) := gram (row_gram d)
#print axioms rows
end Twenty
