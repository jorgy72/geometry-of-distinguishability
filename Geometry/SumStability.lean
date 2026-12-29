import Geometry.SumUnique
/-!
Sharp prefix stability. The minimum excess allowing a change at position
i (positions start at one) is exactly k^(n-i).
-/
namespace SumDial
variable {k m n j i : ℕ} {f a b r : ℕ → ℕ}

def Canonical (k : ℕ) (r f a b : ℕ → ℕ) (j : ℕ) : Prop :=
  a (j+1) = k * cap k r j + 1 ∧ b (j+1) = cap k r (j+1) ∧
    ∀ x, cap k r j < x → x ≤ cap k r (j+1) → f x = j+1

namespace Scheme
theorem restrict (w : Scheme k n r f a b) (hm : m ≤ n) : Scheme k m r f a b :=
  ⟨w.arity,w.nil,w.base,fun j hj => w.sorted j (lt_of_lt_of_le hj hm),
      fun j hj => w.pos j (lt_of_lt_of_le hj hm),fun j hj => w.width j (lt_of_lt_of_le hj hm),
      fun j hj => w.hits j (lt_of_lt_of_le hj hm)⟩

theorem excess (w : Scheme k n r f a b) (hj : j ≤ n)
    (bad : cap k r j < (owned f j (b j)).card) :
    cap k r n + k^(n-j) ≤ b n := by
  have grow (t : ℕ) (ht : j+t ≤ n) :
      cap k r (j+t) + k^t ≤ (owned f (j+t) (b (j+t))).card := by
    induction t with
    | zero => simpa using bad
    | succ t ih =>
      have p := Nat.mul_le_mul_left k (ih (by omega))
      rw [Nat.mul_add,← pow_succ'] at p
      rw [← Nat.add_assoc,cap]
      have e := w.step (j:=j+t) (by omega)
      omega
  have last := grow (n-j) (by omega)
  rw [Nat.add_sub_of_le hj] at last
  have z : (owned f n (b n)).card ≤ (Finset.Icc 1 (b n)).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  rw [Nat.card_Icc] at z
  omega

theorem stable (w : Scheme k n r f a b) (hm : m ≤ n)
    (small : b n < cap k r n + k^(n-m)) : ∀ j < m, Canonical k r f a b j := by
  have tight : (owned f m (b m)).card = cap k r m := by
    have low := w.lower hm
    by_contra bad
    exact (not_le.mpr small) (w.excess hm (by omega))
  exact (w.restrict hm).rigidCount tight

theorem rigidity (w : Scheme k n r f a b) (tight : b n = cap k r n) :
    ∀ j < n, Canonical k r f a b j := by
  exact w.stable le_rfl (by simp [tight])

end Scheme

def bump (r : ℕ → ℕ) (m t : ℕ) := r t + if t = m then 1 else 0

theorem unchanged (k : ℕ) (r : ℕ → ℕ) (h : j < m) :
    cap k (bump r m) j = cap k r j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [cap,cap, ih (by omega)]
    simp [bump,h.ne]

theorem raised (k : ℕ) (r : ℕ → ℕ) (pos : 1 ≤ m) (hm : m ≤ n) :
    cap k (bump r m) n = cap k r n + k^(n-m) := by
  have grow (t : ℕ) : cap k (bump r m) (m+t) = cap k r (m+t) + k^t := by
    induction t with
    | zero =>
      cases m with
      | zero => omega
      | succ i =>
        rw [Nat.add_zero,cap,cap,unchanged k r (Nat.lt_succ_self i)]
        simp [bump,Nat.add_assoc]
    | succ t ih =>
      rw [←Nat.add_assoc,cap,cap,ih,Nat.mul_add,pow_succ']
      have h : m+t+1 ≠ m := by omega
      simp only [bump, if_neg h, Nat.add_zero]
      omega
  simpa only [Nat.add_sub_of_le hm] using grow (n-m)

theorem canChange (hk : 2 ≤ k) (hp : ∀ j < n, 0 < r (j+1)) (hj : j < n) :
    ∃ f a b, Scheme k n r f a b ∧ b n = cap k r n + k^(n-(j+1)) ∧
      a (j+1) = k*cap k r j + 2 ∧ ¬ Canonical k r f a b j := by
  let v := bump r (j+1)
  let lo := fun i => first k v i + if i=j+1 then 1 else 0
  have hv : ∀ i < n, 0 < v (i+1) := by
    intro i h
    have := hp i h
    dsimp [v,bump]
    omega
  have q := achieve hk hv
  have eq : lo (j+1) = k*cap k r j + 2 := by
    dsimp [lo,v]
    rw [first,unchanged k r (Nat.lt_succ_self j)]
    simp [Nat.add_assoc]
  refine ⟨shell k v n, lo, cap k v, ?_, raised k r (by omega) hj,eq,?_⟩
  · refine ⟨hk,q.nil,q.base,?_,?_,?_,?_⟩
    · intro i h
      exact lt_of_lt_of_le (q.sorted _ h) (Nat.le_add_right _ _)
    · intro i h
      have p := q.pos _ h
      have z := q.width _ h
      have t := hp i h
      unfold lo
      unfold v at *
      unfold bump at *
      omega
    · intro i h
      have z := q.width _ h
      have p := q.pos _ h
      have t := hp i h
      unfold lo
      unfold v at *
      unfold bump at *
      omega
    · intro i h t lower upper
      exact q.hits _ h t (le_trans (Nat.le_add_right _ _) lower) upper
  · intro c
    have := c.1
    omega

end SumDial
