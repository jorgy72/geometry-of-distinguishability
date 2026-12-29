import Geometry.Menus
/-! Signed support cancellation, including the marker responses. -/
namespace Twenty
open Finset Twin

def sgn (s : Bool) : ℤ := if s then -1 else 1

theorem same_bits (u v : Bool) :
    (∑ c : Bool, yes (u ^^ c)*yes (v ^^ c)) = agree u v := by
  rw [Fintype.sum_bool]
  cases u <;> cases v <;> decide

theorem dense_mass (x y : Lab) :
    (∑ a : Dense, yes (affine x a)*yes (affine y a)) =
      255 + 256 * delta x.val y.val := by
  rw [Fintype.sum_prod_type]
  simp only [affine,same_bits]
  have h := pair_balance x.val y.val
  rw [splitNZ] at h
  have s : count 9 = 512 := by simp [count,Word,Fintype.card_fun]
  rw [nil_pair,nil_pair,s,show agree false false = 1 from rfl] at h
  change 2 * ((1:ℤ) + ∑ a : Lab, agree (pair a.val x.val) (pair a.val y.val)) = _ at h
  linarith

theorem cut_mass (x y : Lab) :
    (∑ c : Cut, yes (thin x (some c))*yes (thin y (some c))) =
      509 + 2 * delta x.val y.val := by
  rw [Fintype.sum_prod_type]
  simp only [thin,same_bits]
  have h := single_sum x.val y.val
  rw [splitNZ] at h
  have s : count 9 = 512 := by simp [count,Word,Fintype.card_fun]
  have a : x.val ≠ nilv 9 := x.property
  have b : y.val ≠ nilv 9 := y.property
  rw [decide_eq_false a,decide_eq_false b,s,show agree false false = 1 from rfl] at h
  change (1:ℤ) + ∑ c : Lab, agree (decide (x.val = c.val)) (decide (y.val = c.val)) = _ at h
  have d (u v : Lab) : decide (u.val = v.val) = decide (u=v) := by simp [Subtype.val_inj]
  simp only [d] at h
  linarith

/-- One marker condition can inspect at most one bank. -/
theorem one_bank (d : Design) (y : Addr) (e : Extra) :
    (∑ m : Mask, sgn (side (.inr (.inr (e,m)))) * yes (mark d y (.inr (.inr (e,m))))) =
    sgn (baseline (underlying e)) := by
  rw [Fintype.sum_option,Fintype.sum_bool]
  cases slot : d.slot y with
  | none =>
    simp only [side,mark,slot]
    cases baseline (underlying e) <;> decide
  | some a =>
    rcases a with ⟨b,k⟩
    simp only [side,mark,slot,flipAt]
    cases b <;> cases (signature d e).val k <;> cases baseline (underlying e) <;> decide

def signed (d : Design) (a : Addr) (x y : Lab) (g : Gate) :=
  sgn (side g) * (yes (support x g)*yes (support y g)) * yes (mark d a g)

theorem compressed (d : Design) (a : Addr) (x y : Lab) (e : Extra) :
    ∑ m : Mask, signed d a x y (.inr (.inr (e,m))) =
    sgn (baseline (underlying e)) * (yes (thin x (underlying e))*yes (thin y (underlying e))) := by
  rw [← one_bank d a e,sum_mul]
  refine sum_congr rfl fun m _ => ?_
  simp only [signed,support]
  ring

theorem cancellation (d : Design) (a : Addr) (x y : Lab) :
    ∑ g : Gate, signed d a x y g = 0 := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_option,
      Fintype.sum_prod_type (fun e : Extra × Mask => signed d a x y (.inr (.inr e)))]
  have m1 (u : Dense) : mark d a (.inl u) = true := by simp [mark]
  have m2 (s : Small) : mark d a (.inr (.inl s)) = true := by simp [mark]
  simp only [compressed]
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type (fun v : Cut × Fin 127 =>
    sgn (baseline (underlying (.inr v))) *
    (yes (thin x (underlying (.inr v)))*yes (thin y (underlying (.inr v)))))]
  simp only [signed,underlying,baseline,side,support,m1,m2,yone,sgn,Bool.false_eq_true,
    if_false,if_true,mul_one,one_mul,neg_mul,sum_const,card_univ,
    nsmul_eq_mul,Fintype.card_fin,Nat.cast_ofNat,sum_neg_distrib,← mul_sum,dense_mass,cut_mass]
  change 255 + 256 * delta _ _ +
    (1 + -(509 + 2 * delta _ _) +
      (64896 * 1 + 127 * -(509 + 2 * delta _ _))) = (0:ℤ)
  ring

theorem with_marker (d : Design) (a : Addr) (x : Lab) :
    ∑ g : Gate, sgn (side g) * (yes (support x g)*yes (mark d a g)) = 0 := by
  simpa only [signed,ysquare,mul_assoc] using cancellation d a x x

theorem without_marker (d : Design) (x y : Lab) :
    ∑ g : Gate, sgn (side g) * (yes (support x g)*yes (support y g)) = 0 := by
  simpa only [signed,clean d d.home,yone,mul_one] using cancellation d origin x y

#print axioms cancellation
end Twenty
