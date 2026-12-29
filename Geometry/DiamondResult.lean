import Geometry.Diamonds

namespace Diamonds
open Finset

set_option maxRecDepth 4000
set_option maxHeartbeats 3000000

def forward (x : ℕ) := lookup there x
def inverse (x : ℕ) := lookup back x

theorem lookup_lt (g x : ℕ) : lookup g x < 2048 :=
  Nat.mod_lt _ (by decide : 0 < 2048)

theorem facts (x : ℕ) (hx : x < 2048) :
    inverse (forward x) = x ∧ forward (inverse x) = x ∧ size (forward x) = size x ∧
    bad (forward x) = good x ∧ good x ≤ top (size x) ∧ size x ≤ 11 := by
  have hs := of_sweep allmatched x (Nat.zero_le _) (show x < 0+2^11 from hx)
  simp only [matched, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hs
  exact ⟨hs.1.1.1.1.1, hs.1.1.1.1.2, hs.1.1.1.2, hs.1.1.2, hs.1.2, hs.2⟩

def joint (f : ℕ → ℕ) (k e : ℕ) : Finset ℕ :=
  (range 2048).filter fun x => size x = k ∧ f x = e

theorem sameHistogram (k e : ℕ) : (joint good k e).card = (joint bad k e).card := by
  apply card_bij (fun x _ => forward x)
  · simp only [joint, mem_filter, mem_range]
    rintro x ⟨hx, hk, he⟩
    obtain ⟨_, _, s, v, _, _⟩ := facts x hx
    exact ⟨lookup_lt _ _, s.trans hk, v.trans he⟩
  · intro a ha b hb he
    have ea := (facts a (mem_range.mp (mem_filter.mp ha).1)).1
    have eb := (facts b (mem_range.mp (mem_filter.mp hb).1)).1
    exact ea.symm.trans ((congrArg inverse he).trans eb)
  · intro b hb
    obtain ⟨h0,hk,he⟩ := mem_filter.mp hb
    have h : forward (inverse b) = b := (facts b (mem_range.mp h0)).2.1
    have lt0 : inverse b < 2048 := lookup_lt _ _
    obtain ⟨_, _, s, v, _, _⟩ := facts (inverse b) lt0
    rw [h] at s v
    exact ⟨inverse b,mem_filter.mpr ⟨mem_range.mpr lt0,s.symm.trans hk,v.symm.trans he⟩,h⟩

def chain (f : ℕ → ℕ) (t : ℕ → ℕ) : Prop :=
  (∀ k, k ≤ 11 → t k < 2048 ∧ size (t k) = k ∧
    ∀ y, y < 2048 → size y = k → f y ≤ f (t k)) ∧
  ∀ i j, i ≤ j → j ≤ 11 → ∀ u, u < 11 → hit (t i) u ≤ hit (t j) u

def path (k : ℕ) : ℕ :=
  [0,1024,1152,1168,1176,1688,1720,1721,1725,1981,2045,2047].getD k 0

def pathOK (k : ℕ) :=
  !(Nat.ble k 11) ||
    (Nat.ble (path k) 2047 && Nat.beq (size (path k)) k && Nat.beq (good (path k)) (top k) &&
      sweep (fun i => !Nat.ble i k || sweep (fun u => Nat.ble (hit (path i) u) (hit (path k) u)) 0 4) 0 4)

theorem checkPath : sweep pathOK 0 4 = true := by rfl

theorem path_facts (k : ℕ) (hk : k ≤ 11) :
    path k < 2048 ∧ size (path k) = k ∧ good (path k) = top k ∧
    ∀ i, i ≤ k → ∀ u, u < 11 → hit (path i) u ≤ hit (path k) u := by
  have hs := of_sweep checkPath k (Nat.zero_le _) (by omega)
  have t : Nat.ble k 11 = true := Nat.ble_eq.mpr hk
  simp only [pathOK,t,Bool.not_true,Bool.false_or,Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] at hs
  exact ⟨Nat.lt_succ_of_le hs.1.1.1,hs.1.1.2,hs.1.2,by
    intro i hi
    have r := of_sweep hs.2 i (Nat.zero_le _) (by omega)
    have u : Nat.ble i k = true := Nat.ble_eq.mpr hi
    simp only [u,Bool.not_true,Bool.false_or,Nat.beq_eq] at r
    intro v hv
    exact Nat.le_of_ble_eq_true (of_sweep r v (Nat.zero_le _) (by omega))⟩

theorem positive : chain good path := by
  constructor
  · intro k hk
    obtain ⟨lt, sz, val, _⟩ := path_facts k hk
    refine ⟨lt,sz,?_⟩
    intro y hy sy
    rw [val, ← sy]
    exact (facts y hy).2.2.2.2.1
  · intro i j h hj
    exact (path_facts j hj).2.2.2 i h

def obstruction (x : ℕ) : Bool :=
  (!Nat.beq (size x) 4 || !Nat.ble 5 (bad x) || Nat.beq (hit x 9) 1) &&
  (!Nat.beq (size x) 7 || !Nat.ble 11 (bad x) || Nat.beq (hit x 9) 0)

theorem allBlocked : sweep obstruction 0 11 = true := by rfl

theorem negative (q : ℕ → ℕ) : ¬ chain bad q := by
  intro h
  obtain ⟨u, s, h4⟩ := h.1 4 (by decide)
  obtain ⟨v, t, h7⟩ := h.1 7 (by decide)
  have p4 : Nat.ble 5 (bad (q 4)) = true := Nat.ble_eq.mpr (h4 808 (by decide) (by rfl))
  have p7 : Nat.ble 11 (bad (q 7)) = true := Nat.ble_eq.mpr (h7 1239 (by decide) (by rfl))
  have hs := of_sweep allBlocked (q 4) (Nat.zero_le _) (show q 4 < 0+2^11 from u)
  have ht := of_sweep allBlocked (q 7) (Nat.zero_le _) (show q 7 < 0+2^11 from v)
  replace hs := (Bool.and_eq_true _ _).mp hs |>.1
  replace ht := (Bool.and_eq_true _ _).mp ht |>.2
  have bs : (size (q 4)).beq 4 = true := Nat.beq_eq.mpr s
  have bt : (size (q 7)).beq 7 = true := Nat.beq_eq.mpr t
  simp only [bs, p4, Bool.not_true, Bool.false_or, Nat.beq_eq] at hs
  simp only [bt, p7, Bool.not_true, Bool.false_or, Nat.beq_eq] at ht
  have eq := h.2 4 7 (by decide) (by decide) 9 (by decide)
  rw [hs, ht] at eq
  exact (by decide : ¬ 1 ≤ 0) eq

theorem separation :
    (∀ k e, (joint good k e).card = (joint bad k e).card) ∧
    (∃ p, chain good p) ∧ ¬ ∃ q, chain bad q :=
  ⟨sameHistogram,⟨path,positive⟩,fun ⟨q,h⟩ => negative q h⟩
end Diamonds

#print axioms Diamonds.separation
