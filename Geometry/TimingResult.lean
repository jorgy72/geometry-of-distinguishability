import Geometry.TimingCurve
/-! Extremal randomization and the square cost of the Timing study. -/
namespace Timing
open Finset
variable {P C I : Type} [DecidableEq P] [DecidableEq C] [Fintype I]
variable {S : P → Finset C} {W : Finset C} {g : ℕ → ℕ} {n d : ℕ}

/-- Assume every complete order loses at least d somewhere, while
a finite mixture has all intermediate losses at most M in expectation
and (n-1)M ≤ d. This is enough to force the pointwise curvature,
the mass inequality and rigidity at square cost. -/
theorem Table.extremal (T : Table S W g n) (h : 3≤n)
    (D : Barrier (score S) g n d) (pos : 0<d)
    (a : I → ℕ → Finset P) (valid : ∀ j, Order (score S) g n (a j))
    (p : I → ℝ) (nonneg : ∀ j, 0≤p j) (total : ∑ j, p j=1)
    (M : ℝ) (cap : ∀ k, 0 < k → k < n →
      ∑ j, p j * loss (score S) g (a j) k ≤ M)
    (limit : ((n-1:ℕ):ℝ)*M ≤ d) :
    Curved g n d ∧ n*(g n-g (n-1)) + n*(n-1)*d ≤ W.card ∧ n*n≤W.card ∧
      (W.card = n*n → d=1 ∧ g n-g (n-1)=1 ∧
        ∀ k≤n, g k+(n-k)*(n-k)=n*n) := by
  have q : Curved g n d := fun t lo hi =>
    T.curve.bend D pos lo hi (D.single pos a valid p nonneg total M cap limit lo hi)
  have u := T.smaller (n-1) (by omega)
  have endt := T.done
  have r := q.mass (c:=g n - g (n-1)) (by omega)
  have s : n*(n-1)+n=n*n := by
    rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
  have z : n ≤ n * (g n - g (n-1)) := Nat.le_mul_of_pos_right _ (by omega)
  have l : n*(n-1) ≤ n*(n-1)*d := Nat.le_mul_of_pos_right _ pos
  refine ⟨q,by omega,by omega,?_⟩
  intro eqn
  have e1 : d=1 := by
    by_contra v
    have y := Nat.mul_lt_mul_of_pos_left (show 1<d by omega)
      (show 0<n*(n-1) by exact Nat.mul_pos (by omega) (by omega))
    omega
  have e2 : g n-g (n-1)=1 := by
    by_contra v
    have y := Nat.mul_lt_mul_of_pos_left (show 1<g n-g (n-1) by omega) (by omega : 0<n)
    omega
  rw [e1] at q
  exact ⟨e1,e2,fun _ le => q.square (by omega) (by omega) le⟩

#print axioms Timing.Table.extremal
end Timing
