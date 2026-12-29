import Geometry.Interpolate
/-! Integer slopes grouped into the adjacent pairs {1,2}, {3,4}, ...
Each change in group contributes to a triangular bound. -/
open Finset
namespace Timing
variable {g : ℕ → ℕ} {n : ℕ}

def level (g : ℕ → ℕ) (j : ℕ) := (g j - g (j-1) - 1)/2

def breaks (g : ℕ → ℕ) (n : ℕ) : Finset ℕ :=
  (range n).filter (fun j => 0<j ∧ level g (j+1)<level g j)

def Decr (g : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ j, 0 < j → j < n → g (j+1) + g (j-1) ≤ 2*g j

theorem Decr.step (D : Decr g n) {i : ℕ} (a : 0<i) (b : i<n) :
    level g (i+1) ≤ level g i := by
  have := D _ a b
  unfold level
  rw [Nat.add_sub_cancel]
  omega

theorem Decr.chord (D : Decr g n) (rise : ∀ i<n, g i < g (i+1))
    {i j : ℕ} (_ij : i<j) (jn : j≤n)
    (gap : ∀ k, i<k → k<j → k ∉ breaks g n) : Chord g i j := by
  let q := level g (i+1)
  have eq : ∀ k, i ≤ k → k < j → level g (k+1) = q := by
    intro k ik
    induction k, ik using Nat.le_induction with
    | base => intro _; rfl
    | succ k ik ih =>
      intro kj
      have lg : k+1 ∉ breaks g n := gap _ (by omega) kj
      have z := D.step (i:=k+1) (by omega) (by omega)
      refine Eq.trans (Nat.le_antisymm z (le_of_not_gt ?_)) (ih (by omega))
      intro e
      exact lg (mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,e⟩)
  have inc (k : ℕ) (ik : i ≤ k) (kj : k < j) :
      g k + (2*q+1) ≤ g (k+1) ∧ g (k+1) ≤ g k + (2*q+2) := by
    have e := eq k ik kj
    rw [level,Nat.add_sub_cancel] at e
    have := rise k (by omega)
    omega
  intro k a b t
  by_cases lt : t ≤ 2*q+1
  · right
    have l : ∀ u, k ≤ u → u ≤ j → g k + (u-k)*t ≤ g u := by
      intro u ku
      induction u,ku using Nat.le_induction with
      | base => simp
      | succ u ku ih =>
        intro uj
        specialize ih (by omega)
        rw [show u+1-k=(u-k)+1 by omega,Nat.add_mul,one_mul]
        have := (inc u (by omega) uj).1
        omega
    exact l j b le_rfl
  left
  induction k, a using Nat.le_induction with
  | base => simp
  | succ u iu ih =>
    specialize ih (by omega)
    rw [show u+1-i=(u-i)+1 by omega,Nat.add_mul,one_mul]
    have := (inc u iu b).2
    omega

theorem breaks_bound (g : ℕ → ℕ)
    (rise : ∀ i<n, g i < g (i+1)) (D : Decr g n) (pos : 0<n) :
    let b := (breaks g n).card
    n + b*(b+1) + 2*(b+1)*level g n ≤ g n := by
  induction n with
  | zero => omega
  | succ k ih =>
    dsimp only
    have r := rise k (by omega)
    have z : 2 * level g (k+1) + 1 + g k ≤ g (k+1) := by
      rw [level,Nat.add_sub_cancel]
      omega
    by_cases e : k=0
    · subst k
      have h : breaks g 1 = ∅ := by ext i; simp [breaks]; omega
      rw [h,card_empty]
      omega
    have pk : 0 < k := by omega
    have d := D.step pk (lt_add_one k)
    specialize ih (fun i u => rise i (by omega))
      (fun i a b => D i a (by omega)) pk
    dsimp only at ih
    by_cases jump : level g (k+1) < level g k
    · have e1 : breaks g (k+1) = insert k (breaks g k) := by
        ext i
        simp [breaks]
        by_cases t : i=k
        · subst i; simp [pk,jump]
        omega
      have fr : k ∉ breaks g k := by simp [breaks]
      rw [e1,card_insert_of_not_mem fr]
      have u := Nat.mul_le_mul_left (2*((breaks g k).card+1)) jump
      nlinarith only [ih,u,z]
    have e1 : breaks g (k+1) = breaks g k := by
      ext i
      simp [breaks]
      by_cases t : i=k
      · subst i; simp [jump]
      omega
    rw [e1, Nat.le_antisymm d (le_of_not_gt jump)]
    omega

variable {P : Type} [DecidableEq P] {f : Finset P → ℕ}

theorem Curve.down (F : Curve f g n) {j : ℕ} (p : 0<j) (q : j<n)
    {B : Finset ℕ} (h : At n B (j-1)) (e : At n B (j+1))
    (can : Possible f g n B) : g (j+1)+g (j-1) ≤ 2*g j := by
  obtain ⟨a,t,m⟩ := can
  obtain ⟨x,y⟩ := t (j-1) (by omega) h
  obtain ⟨u,v⟩ := t (j+1) q e
  have sub := m (j-1) (j+1) (by omega) q h e
  have d := F.rise (j-1) (by omega)
  rw [Nat.sub_add_cancel p] at d
  have bd : f (a (j+1)) ≤ f (a (j-1)) +
      ((a (j+1)).card-(a (j-1)).card)*(g j-g (j-1)) := by
    apply F.sub sub
    intro i _ ni
    have w : (insert i (a (j-1))).card = j := by
      rw [card_insert_of_not_mem ni,x,Nat.sub_add_cancel p]
    have c := F.cap (insert i (a (j-1))) (by omega)
    rw [w] at c
    omega
  rw [x,y,u,v,show j+1-(j-1)=2 by omega] at bd
  omega

end Timing
