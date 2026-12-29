import Geometry.RowLaw
/-! The named joint laws of the tests and their exact balances. -/
namespace Twenty
open Finset Twin Prices

def unpack : (Option Lab × Addr × Bool) ≃ W where
  toFun t := world t.2.1 t.1 t.2.2
  invFun w := (name w,address w,pad w)
  left_inv _ := rfl
  right_inv _ := rfl

theorem reindex (f : W → ℤ) :
    ∑ w, f w = ∑ x, ∑ a, ∑ z, f (world a x z) := by
  rw [← Equiv.sum_comp unpack f,Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type]
  rfl

abbrev Padded := Option (Chan × Gate)
def base (d : Design) (b : Bool) (x : Option Lab) : Padded → Addr → Bool
  | none, _ => false
  | some (j,g), y => raw d b y j g x

theorem bvalue (d : Design) (b : Bool) (x : Option Lab) (q : Padded) (y : Addr)
    (z : Bool) :
    table d b (world y x z) (.inr q) = (base d b x q y ^^ z) := by
  rcases q with _|⟨j,g⟩
  · simp only [base,Bool.false_xor]; rfl
  · rfl

theorem base_gram (d : Design) (x : Option Lab) (p q : Padded) :
    dot (base d false x p) (base d false x q) =
    dot (base d true x p) (base d true x q) := by
  rcases p with _|⟨j,g⟩
  · simp only [dot,base,yzero,zero_mul]
  rcases q with _|⟨k,h⟩
  · simp only [dot,base,yzero,mul_zero]
  cases x with
  | none => simp only [dot,base,raw]
  | some x =>
    have expand (b : Bool) :
        dot (base d b (some x) (some (j,g))) (base d b (some x) (some (k,h))) =
        N2 j k (b ^^ side g) (b ^^ side h) * (yes (support x g)*yes (support x h)) := by
      unfold dot N2
      rw [sum_mul]
      refine sum_congr rfl fun y _ => ?_
      simp only [base,raw,yand]; ring
    rw [expand,expand,Bool.false_xor,Bool.false_xor,Bool.true_xor,Bool.true_xor,change_both]

theorem pad_sum (b : Bool) : ∑ z : Bool, yes (b ^^ z) = 1 := by
  rw [Fintype.sum_bool]; cases b <;> decide

theorem column_gram (d : Design) (p q : Test) :
    dot (fun w => table d false w p) (fun w => table d false w q) =
    dot (fun w => table d true w p) (fun w => table d true w q) := by
  unfold dot
  rw [reindex,reindex]
  refine sum_congr rfl fun x _ => ?_
  rcases p with i|p <;> rcases q with k|q
  · rfl
  · simp only [at_addr,bvalue,← mul_sum,pad_sum]
  · simp only [at_addr,bvalue,← sum_mul,pad_sum]
  · rw [sum_comm]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun z _ => ?_
    simp only [bvalue]
    exact padded (base_gram d x p p) (base_gram d x q q) (base_gram d x p q) z z

theorem columns (d : Design) : law 2 (flip (table d false)) (flip (table d true)) :=
  gram (column_gram d)

theorem coordinate {m : ℕ} (j : Fin m) :
    2*(∑ a : Word m, yes (a j)) = (2:ℤ)^m := by
  have h := pair_half (unit j) (unit_ne j)
  simpa only [pair_symm _ (unit j),reads,count,Word,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat] using h

theorem axis_half (i : Axis) : ∑ y : Addr, yes (readBit y i) = 512 := by
  rw [Fintype.sum_prod_type]
  cases i with
  | inl j =>
    have h := coordinate j
    rw [← Equiv.sum_comp (vectors 6) (fun x => yes (x j))] at h
    change 2 * ∑ u : Option Chan, yes (bits u j) = (2:ℤ)^6 at h
    simp only [readBit,sum_const,nsmul_eq_mul,card_univ,tsize,Nat.cast_ofNat,← mul_sum]
    linarith
  | inr j =>
    have h := coordinate j
    change 2 * ∑ u : Tag, yes (u j) = (2:ℤ)^4 at h
    simp only [readBit,sum_const,nsmul_eq_mul,card_univ,Fintype.card_option,csize,
      Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    linarith

theorem balanced (d : Design) (b : Bool) (q : Test) :
    ∑ w, yes (table d b w q) = 524288 := by
  rw [reindex]
  cases q with
  | inl i =>
    simp only [at_addr,sum_const,card_univ,nsmul_eq_mul,Fintype.card_bool,← mul_sum,axis_half,
      Fintype.card_option,lsize]
    norm_num
  | inr q =>
    simp only [bvalue,pad_sum,sum_const,card_univ,nsmul_eq_mul,asize,Fintype.card_option,lsize]
    norm_num

#print axioms columns
#print axioms balanced
end Twenty
