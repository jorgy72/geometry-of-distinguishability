import Geometry.Signed
import Geometry.Budget
/-! Binary addresses and the ternary status array. -/
namespace Twenty
open Finset Twin
abbrev nilv (n : ℕ) : Word n := fun _ => false
abbrev NZ (n : ℕ) := {x : Word n // x ≠ nilv n}
abbrev Chan := NZ 6
abbrev Lab := NZ 9
abbrev Tag := Budget.Tag
abbrev Addr := Option Chan × Tag
abbrev W := Budget.Worlds Chan Lab

variable {m : ℕ}
def bits : Option (NZ m) → Word m
  | none => nilv m
  | some a => a.val

theorem bits_inj : Function.Injective (@bits m) := by
  rintro (_|a) (_|b) e
  · rfl
  · exact (b.property e.symm).elim
  · exact (a.property e).elim
  · exact congrArg some (Subtype.ext e)

theorem bits_onto : Function.Surjective (@bits m) := by
  intro w
  by_cases h : w = nilv m
  · exact ⟨none,h.symm⟩
  · exact ⟨some ⟨w,h⟩,rfl⟩

noncomputable def vectors (n : ℕ) : Option (NZ n) ≃ Word n :=
  Equiv.ofBijective bits ⟨bits_inj,bits_onto⟩

theorem sized (n : ℕ) : Fintype.card (NZ n) + 1 = 2^n := by
  have e := Fintype.card_congr (vectors n)
  rwa [Fintype.card_option,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] at e

theorem csize : Fintype.card Chan = 63 := by unfold Chan; have := sized 6; omega
theorem lsize : Fintype.card Lab = 511 := by unfold Lab; have := sized 9; omega
theorem tsize : Fintype.card Tag = 16 := by simp [Tag,Budget.Tag,Fintype.card_fun]
theorem asize : Fintype.card Addr = 1024 := by
  simp only [Addr,Fintype.card_prod,tsize,Fintype.card_option,csize]
theorem wsize : Fintype.card W = 1048576 := by
  rw [Budget.size,csize,lsize]

theorem splitNZ (f : Word m → ℤ) :
    ∑ w, f w = f (nilv m) + ∑ x : NZ m, f x.val := by
  rw [← Equiv.sum_comp (vectors m) f,Fintype.sum_option]
  rfl

theorem unit_ne (j : Fin m) : unit j ≠ nilv m := by
  intro e; have := congrFun e j; simp [unit,nilv] at this

def point (j : Fin m) : NZ m := ⟨unit j,unit_ne j⟩

theorem pair_symm (a b : Word m) : pair a b = pair b a := by
  unfold pair
  simp only [and_comm]

@[simp] theorem pair_nil (a : Word m) : pair a (nilv m) = false := by simp [pair,nilv]
@[simp] theorem nil_pair (a : Word m) : pair (nilv m) a = false := by simp [pair,nilv]
@[simp] theorem yzero : yes false = 0 := rfl
@[simp] theorem yone : yes true = 1 := rfl

theorem both_one (x y : Bool) :
    2*(yes x*yes y) = agree x y + yes x + yes y - 1 := by
  cases x <;> cases y <;> decide

theorem pair_half (a : Word m) (ne : a ≠ nilv m) :
    2*(∑ x, yes (pair x a)) = count m := by
  have p := pair_balance a (nilv m)
  have h (x : Word m) : agree (pair x a) (pair x (nilv m)) = 1 - yes (pair x a) := by
    rw [pair_nil]; cases pair x a <;> decide
  simp only [h,delta,ne,if_false,add_zero,mul_one,sum_sub_distrib,sum_const,
    nsmul_eq_mul,card_univ,count] at p
  unfold count
  linarith

def partner : Fin 6 → Fin 6
  | 0 => 1
  | 1 => 0
  | 2 => 3
  | 3 => 2
  | 4 => 5
  | _ => 4

theorem inv_partner : Function.Involutive partner := by
  intro i; fin_cases i <;> rfl
def dual (a : Word 6) : Word 6 := fun j => a (partner j)
theorem inv_dual : Function.Involutive dual := by
  intro a; funext i; simp only [dual, inv_partner i]
theorem dual_nonzero (x : Chan) : dual x.val ≠ nilv 6 := by
  intro h; exact x.property (inv_dual.injective (show dual x.val = dual (nilv 6) from h))

def alt (x y : Word 6) := pair x (dual y)

theorem alt_symm (x y : Word 6) : alt x y = alt y x := by
  unfold alt
  rw [pair_symm]
  have h (x y : Word 6) :
      (∑ k, if dual y k ∧ x k then (1:ℕ) else 0) =
      ∑ k, if y k ∧ dual x k then 1 else 0 := by
    apply Fintype.sum_equiv (Function.Involutive.toPerm _ inv_partner)
    intro i
    change (if y (partner i) ∧ x i then (1:ℕ) else 0) =
      (if y (partner i) ∧ x (partner (partner i)) then 1 else 0)
    rw [inv_partner i]
  simp only [pair,h]

theorem alternating (a : Word 6) : alt a a = false := by
  let f := fun i : Fin 6 => if a i ∧ a (partner i) then (1:ℕ) else 0
  have p : f 1 = f 0 := by
    change (if a 1 ∧ a 0 then (1:ℕ) else 0) = (if a 0 ∧ a 1 then 1 else 0)
    simp only [and_comm]
  have q : f 3 = f 2 := by
    change (if a 3 ∧ a 2 then (1:ℕ) else 0) = (if a 2 ∧ a 3 then 1 else 0)
    simp only [and_comm]
  have r : f 5 = f 4 := by
    change (if a 5 ∧ a 4 then (1:ℕ) else 0) = (if a 4 ∧ a 5 then 1 else 0)
    simp only [and_comm]
  have total : ∑ i, f i = f 0+f 1+f 2+f 3+f 4+f 5 := by
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,Nat.add_zero]
    change f 0+(f 1+(f 2+(f 3+(f 4+f 5)))) = _
    ring
  change decide ((∑ i, f i) % 2 = 1) = false
  rw [total,p,q,r,decide_eq_false_iff_not]
  omega

/-- false selects the plus positions, true the minus positions. -/
def live (j : Chan) (s : Bool) : Addr → Bool
  | (none,_) => !s
  | (some i,t) => if s then (decide (t=Budget.zero) && alt i.val j.val) else decide (i=j)

theorem disjoint_role (j : Chan) (y : Addr) :
    (live j false y && live j true y) = false := by
  rcases y with ⟨(_|i),t⟩
  · rfl
  by_cases e : i=j
  · subst i; simp [live,alternating]
  · simp [live,e]

theorem yand (a b : Bool) : yes (a && b) = yes a * yes b := by
  cases a <;> cases b <;> decide
theorem yoff (a : Bool) : yes (!a) = 1-yes a := by cases a <;> decide
theorem ysquare (a : Bool) : yes a * yes a = yes a := by cases a <;> decide

theorem ydec {p : Prop} [Decidable p] : yes (decide p) = if p then 1 else 0 := by
  by_cases h : p <;> simp [h]

theorem cweight (j : Chan) : ∑ i : Chan, yes (alt i.val j.val) = 32 := by
  have h := pair_half (dual j.val) (dual_nonzero j)
  rw [splitNZ] at h
  have c : count 6 = 64 := by simp [count,Word,Fintype.card_fun]
  rw [nil_pair,yzero,c] at h
  unfold alt
  change 2 * ((0:ℤ) + ∑ i : Chan, yes (pair i.val (dual j.val))) = 64 at h
  linarith

theorem joint_weight (j k : Chan) (ne : j ≠ k) :
    ∑ i : Chan, yes (alt i.val j.val)*yes (alt i.val k.val) = 16 := by
  have dn : dual j.val ≠ dual k.val := fun e => ne (Subtype.ext (inv_dual.injective e))
  have h := pair_balance (dual j.val) (dual k.val)
  have c : count 6 = 64 := by simp [count,Word,Fintype.card_fun]
  rw [splitNZ,c] at h
  have j0 := cweight j
  have k0 := cweight k
  simp only [nil_pair,delta,dn,if_false] at h
  have z : agree false false = 1 := rfl
  rw [z] at h
  have expr : 2 * ∑ i : Chan, yes (alt i.val j.val)*yes (alt i.val k.val) =
      (∑ i : Chan, agree (alt i.val j.val) (alt i.val k.val)) +
      (∑ i : Chan, yes (alt i.val j.val)) + (∑ i : Chan, yes (alt i.val k.val)) - 63 := by
    simp only [mul_sum,both_one,sum_sub_distrib,sum_add_distrib,sum_const,card_univ,
      nsmul_eq_mul,csize,Nat.cast_ofNat,mul_one]
  rw [j0,k0] at expr
  unfold alt at *
  change 2 * ((1:ℤ) + ∑ i : Chan, agree (pair i.val (dual j.val)) (pair i.val (dual k.val))) = 64*(1+0) at h
  linarith

def N1 (j : Chan) (s : Bool) := ∑ y, yes (live j s y)
def N2 (j k : Chan) (s t : Bool) := ∑ y, yes (live j s y)*yes (live k t y)

theorem single (j : Chan) (s : Bool) : N1 j s = 32 := by
  unfold N1
  rw [Fintype.sum_prod_type,Fintype.sum_option]
  cases s
  · simp [live,ydec,tsize]
  · simp [live,yand,ydec,ite_mul,cweight]

theorem match2 (j : Chan) (s : Bool) : N2 j j s s = 32 := by
  simpa [N2,ysquare,N1] using single j s

theorem live11 (j k : Chan) (ne : j ≠ k) : N2 j k true true = 16 := by
  unfold N2
  rw [Fintype.sum_prod_type,Fintype.sum_option]
  simpa [live,yand,ydec,ite_mul,mul_ite] using joint_weight j k ne

theorem live00 (j k : Chan) (ne : j ≠ k) : N2 j k false false = 16 := by
  unfold N2
  rw [Fintype.sum_prod_type,Fintype.sum_option]
  have h (i : Chan) :
      yes (decide (i=j))*yes (decide (i=k)) = 0 := by
    by_cases e : i=j
    · subst i; simp [ne]
    · simp [e]
  simp [live,tsize,h]

theorem mixed (j k : Chan) : N2 j k false true = yes (alt j.val k.val) := by
  unfold N2
  rw [Fintype.sum_prod_type,Fintype.sum_option]
  simp [live,yand,ydec,ite_mul,mul_ite]

theorem mixed' (j k : Chan) : N2 j k true false = yes (alt j.val k.val) := by
  rw [alt_symm,← mixed]; simp only [N2,mul_comm]

theorem change_both (j k : Chan) (s t : Bool) : N2 j k s t = N2 j k (!s) (!t) := by
  by_cases e : j=k
  · subst k; cases s <;> cases t <;> simp [match2,mixed,mixed']
  cases s <;> cases t <;> simp [live11 j k e,live00 j k e,mixed,mixed']

theorem active_distinct {j k : Chan} {s t : Bool} (same : ∀ y, live j s y = live k t y) :
    j=k ∧ s=t := by
  have h : N2 j k s t = 32 := by
    simpa only [N2,same] using match2 k t
  have bn : yes (alt j.val k.val) ≠ 32 := by cases alt j.val k.val <;> decide
  by_cases eq : j=k
  · refine ⟨eq,?_⟩; cases s <;> cases t <;> first | rfl | simp_all only [mixed,mixed']
  cases s <;> cases t <;> simp only [mixed,mixed',live11 j k eq,live00 j k eq] at h <;> omega

#print axioms change_both
#print axioms active_distinct
end Twenty
