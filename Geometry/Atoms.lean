import Geometry.Markers
open Finset Twin Prices
namespace Simple
/-! Compression by a factor of four in the old construction.
    The new rows are first given a constant response on all gates. -/

abbrev Principal (m s : ℕ) := World (m+2) s
abbrev State (m s : ℕ) := Principal m s ⊕ Idx m
abbrev Plain (m s : ℕ) := Common (m+2) s ⊕ Option (Fin (m+2))
abbrev Gate (m : ℕ) := Dense m ⊕ (Sparse m × Mask)
abbrev Test (m s : ℕ) := Plain m s ⊕ Gate m

variable {m s : ℕ}

def entry (w : Principal m s) (u : Bool) : Base m → Bool
  | .inl (a,b) => if parity w.2 = u then pair a w.1 ^^ b else false
  | .inr (.inl _) => decide (parity w.2 = u)
  | .inr (.inr (.inl ((i,b),_))) =>
     if parity w.2 = u then false else decide (w.1=i) ^^ b
  | .inr (.inr (.inr _)) => decide (parity w.2 ≠ u)

def pre (u : Bool) (a : Base m) : State m s → Bool
  | .inl w => entry w u a
  | .inr _ => true

def gap (x y z : State m s) (a : Base m) : ℤ :=
  triple (pre false a x) (pre false a y) (pre false a z)
    - triple (pre true a x) (pre true a y) (pre true a z)


abbrev Old (m : ℕ) := Plus (m+2) ⊕ Minus (m+2)

def shrink : Old m → Base m
  | .inl (.inl (v,_)) => .inl v
  | .inl (.inr (i,_)) => .inr (.inl (i, fun _ => false))
  | .inr (.inl (v,_)) => .inr (.inr (.inl (v,fun _ => false)))
  | .inr (.inr (i,_)) => .inr (.inr (.inr i))


theorem entry_compat (u : Bool) (v : Principal m s) (p : Old m) :
    entry v u (shrink p) = test u v (.inr p) := by
  rcases p with ((⟨⟨a,b⟩,k⟩|⟨i,j⟩)|(⟨⟨i,b⟩,j⟩|⟨i,k⟩)) <;>
    simp [shrink,entry,test,pos,neg]


theorem compress (x y z : State m s) :
    (∑ p : Old m, gap x y z (shrink p)) = 4*(∑ a : Base m, gap x y z a) := by
  let f := gap x y z
  let O : Word m := fun _ => false
  have e (t : State m s) (b) (i : Idx m) (j : Word m) :
      pre b (.inr (.inl (i,j))) t = pre b (.inr (.inl (i,O))) t := by cases t <;> rfl
  have e' (t : State m s) (b) (a : Dense m) (j : Word m) :
      pre b (.inr (.inr (.inl (a,j)))) t = pre b (.inr (.inr (.inl (a,O)))) t := by
    rcases a with ⟨i,c⟩
    cases t <;> rfl
  have fj (i : Idx m) (j : Word m) :
      f (.inr (.inl (i,j))) = f (.inr (.inl (i,O))) := by unfold f gap; simp only [e]
  have fj' (a : Dense m) (j : Word m) :
      f (.inr (.inr (.inl (a,j)))) = f (.inr (.inr (.inl (a,O)))) := by
    unfold f gap; simp only [e']
  change (∑ p : Old m, f (shrink p)) = 4*(∑ a : Base m, f a)
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,shrink,fj,fj',sum_const,
    card_univ,nsmul_eq_mul,← mul_sum,Fintype.card_fin]
  simp only [Word,Idx,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,pow_add,
    Nat.cast_ofNat,Nat.cast_mul,Nat.cast_pow]
  unfold O
  ring


theorem principal_gap (v w t : Principal m s) :
    ∑ a : Base m, gap (.inl v) (.inl w) (.inl t) a = 0 := by
  have old := t3_equal v w t
  unfold t3 at old
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type (α₁ := Common (m+2) s)
    (α₂ := Old m) (f := fun c => triple (test true v c) (test true w c) (test true t c))] at old
  have h : ∑ p : Old m, gap (.inl v) (.inl w) (.inl t) (shrink p) = 0 := by
    simp only [gap,pre,entry_compat,sum_sub_distrib,sub_eq_zero]
    exact add_left_cancel old
  rw [compress] at h
  omega


theorem complete_gap (v w t : State m s) : ∑ a : Base m, gap v w t a = 0 := by
  have two (x y : Principal m s) : ∑ a, gap (.inl x) (.inl y) (.inr (top m)) a = 0 := by
    refine Eq.trans (sum_congr rfl ?_) (principal_gap x y y)
    intro a _
    simp [gap,pre,triple,yes]
    split_ifs <;> norm_num
  have one (x : Principal m s) : ∑ a, gap (.inl x) (.inr (top m)) (.inr (top m)) a = 0 := by
    refine Eq.trans (sum_congr rfl ?_) (principal_gap x x x)
    intro a _
    simp [gap,pre,triple,yes]
    split_ifs <;> norm_num
  rcases v with v | v <;> rcases w with w | w <;> rcases t with t | t
  · exact principal_gap _ _ _
  · exact two v w
  · simpa only [gap,pre,triple,show yes true = 1 from rfl,mul_one,one_mul] using two v t
  · exact one v
  · simpa only [gap,pre,triple,show yes true = 1 from rfl,mul_one,one_mul] using two w t
  · exact Eq.trans (sum_congr rfl fun a _ => by simp only [gap,pre,triple,show yes true = 1 from rfl,mul_one,one_mul]) (one w)
  · exact Eq.trans (sum_congr rfl fun a _ => by simp only [gap,pre,triple,show yes true = 1 from rfl,mul_one,one_mul]) (one t)
  · simp [gap,pre]

#print axioms complete_gap
end Simple
