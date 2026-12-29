import Geometry.SumShell

/-!
No spare dial positions at equality. Every target window, all its
endpoints and the color of every usable setting are forced.
-/
namespace SumDial
open Finset

theorem decompose (k u s : ℕ) (h : s ≤ k*u) :
    ∃ l : List ℕ, l.length ≤ k ∧ l.sum = s ∧ ∀ i ∈ l, i ≤ u := by
  induction k generalizing s with
  | zero =>
    rw [Nat.zero_mul] at h
    exact ⟨[],by simp,by simp; omega,by simp⟩
  | succ k ih =>
    rw [Nat.succ_mul] at h
    obtain ⟨l,hl,sl,bl⟩ := ih (s-u) (by omega)
    refine ⟨min s u :: l, by simp; omega,?_,?_⟩
    · rw [List.sum_cons,sl]
      omega
    · intro x hx
      rcases List.mem_cons.mp hx with e|e
      · omega
      · exact bl _ e

variable {k m n i j : ℕ} {f a b r : ℕ → ℕ}
namespace Scheme

theorem cards (w : Scheme k n r f a b) (last : (owned f n (b n)).card = cap k r n) (hj : j ≤ n) :
    (owned f j (b j)).card = cap k r j := by
  induction hj using Nat.decreasingInduction with
  | self => exact last
  | of_succ j hj ih =>
    have h := w.lower hj.le
    by_contra bad
    have kpos := w.arity
    have q := Nat.mul_lt_mul_of_pos_left (lt_of_le_of_ne h (Ne.symm bad)) (show 0 < k by omega)
    have t := w.step hj
    rw [ih,cap] at t
    omega

private theorem fullBefore (w : Scheme k n r f a b) (last : (owned f n (b n)).card = cap k r n)
    (hj : j ≤ n) (bj : b j = cap k r j) (hi : i ≤ b j) : f i ≤ j := by
  by_cases u : i = 0
  · rw [u,w.nil]
    omega
  have e : owned f j (b j) = Icc 1 (b j) := by
    apply eq_of_subset_of_card_le (filter_subset _ _)
    change (Icc 1 (b j)).card ≤ (owned f j (b j)).card
    rw [Nat.card_Icc,w.cards last hj]
    omega
  have x : i ∈ owned f j (b j) := by
    rw [e,mem_Icc]
    omega
  exact (own.mp x).2.2

theorem forcedTail (w : Scheme k n r f a b) (last : (owned f n (b n)).card = cap k r n)
    (hj : j < n) (bj : b j = cap k r j) :
    fresh f j (b (j+1)) = Icc (a (j+1) - (k-1)*b j) (b (j+1)) := by
  have h := w.spaced hj
  have lo := w.pos _ hj
  symm
  apply eq_of_subset_of_card_le
  · intro v hv
    rw [mem_Icc] at hv
    rw [newcolor]
    refine ⟨by omega,?_⟩
    by_cases p : a (j+1) ≤ v
    · exact (w.hits j hj v p hv.2).self (by have := w.arity; omega)
    obtain ⟨l,hl,sl,bl⟩ := decompose (k-1) (b j) (a (j+1)-v) (by omega)
    apply (w.hits _ hj (a (j+1)) le_rfl lo).residual v l
    · have := w.arity
      omega
    · omega
    · intro x hx
      exact Nat.ne_of_lt (Nat.lt_succ_of_le (w.fullBefore last hj.le bj (bl _ hx)))
  · have z := combine (f:=f) (m:=j) ((w.sorted _ hj).le.trans lo)
    rw [w.cards last hj.le,w.cards last hj,cap,← bj] at z
    have iden : k*b j = (k-1)*b j + b j := by
      have hk : 1 ≤ k := by have := w.arity; omega
      rw [←Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel hk]
    rw [Nat.card_Icc]
    have q := w.width _ hj
    omega

theorem firstForced (w : Scheme k n r f a b) (last : (owned f n (b n)).card = cap k r n)
    (hj : j < n) (bj : b j = cap k r j) : a (j+1) = k*b j + 1 := by
  have h := w.hits j hj _ le_rfl (w.pos j hj)
  have below : k*b j < a (j+1) := by
    by_contra u
    obtain ⟨l,hl,sl,bl⟩ := decompose k (b j) (a (j+1)) (by omega)
    obtain ⟨x,hx,cx⟩ := h l hl sl
    have t := w.fullBefore last hj.le bj (bl x hx)
    omega
  by_contra bad
  let d := a (j+1) - (k*b j+1)
  have hd : 0 < d := by dsimp [d]; omega
  have he : a (j+1) = k*b j + 1 + d := by dsimp [d]; omega
  have hkd := Nat.mul_le_mul_right d w.arity
  rw [Nat.two_mul] at hkd
  obtain ⟨l,hl,sl,bl⟩ := decompose k (b j + d) (a (j+1)) (by
    rw [Nat.mul_add]
    omega)
  obtain ⟨x,hx,cx⟩ := h l hl sl
  have pos : x ≠ 0 := fun z => by rw [z,w.nil] at cx; omega
  have z := term_le hx
  have y := w.pos j hj
  have mem : x ∈ fresh f j (b (j+1)) := newcolor.mpr ⟨by omega,cx⟩
  rw [w.forcedTail last hj bj,mem_Icc] at mem
  have iden : k*b j = (k-1)*b j + b j := by
    have hk : 1 ≤ k := by have := w.arity; omega
    rw [←Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel hk]
  have up := bl x hx
  omega

theorem endpoints (w : Scheme k n r f a b) (last : (owned f n (b n)).card = cap k r n) (hj : j ≤ n) :
    b j = cap k r j := by
  induction j with
  | zero => exact w.base
  | succ j ih =>
    have h := ih (by omega)
    have e := w.firstForced last hj h
    have z := w.width j hj
    have t := w.pos j hj
    rw [cap,← h]
    omega

theorem rigidCount (w : Scheme k n r f a b) (last : (owned f n (b n)).card = cap k r n) :
    ∀ j < n, a (j+1) = k * cap k r j + 1 ∧ b (j+1) = cap k r (j+1) ∧
      ∀ x, cap k r j < x → x ≤ cap k r (j+1) → f x = j+1 := by
  intro j hj
  have h := w.endpoints last hj.le
  have e := w.firstForced last hj h
  have v := w.endpoints (j:=j+1) last hj
  refine ⟨by rwa [←h],v,?_⟩
  intro x le up
  have iden : k*b j = (k-1)*b j + b j := by
    have hk : 1 ≤ k := by have := w.arity; omega
    rw [←Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel hk]
  have z : x ∈ fresh f j (b (j+1)) := by
    rw [w.forcedTail last hj h,mem_Icc]
    omega
  exact (newcolor.mp z).2

end Scheme
end SumDial
