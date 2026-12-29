import Geometry.RoleMenu
/-! Combined statement in terms of the two literal readouts. -/
noncomputable section
namespace Coedit
variable {n l : ℕ}

def Separated (w : List Bool) (e : Edit) (y : Bool) :=
  let u := outputs w e y true
  let v := outputs w e y false
  u.2=1 ∧ v.2=1 ∧ Cross (1/10) u.1 v.1

def Achieves (w : List Bool) (L : Set ℝ) :=
  ∃ e : Edit, ∃ y : Bool, e.allowed L ∧ e.cost ≤ 2 ∧ Separated w e y

theorem literalHit (w : List Bool) (L : Set ℝ) :
    Achieves w L ↔ FreeHit w L := by
  constructor
  · rintro ⟨e,y,ok,c,u⟩
    unfold Separated at u
    simp only [literal] at u
    have q : Turn (shift y) := by cases y <;> simp [Turn,shift]
    exact ⟨e,shift y,ok,c,q,u.2.2⟩
  · rintro ⟨e,t,ok,c,s,v⟩
    rcases s with rfl|rfl
    · refine ⟨e,true,ok,c,?_⟩
      simp only [Separated,literal]
      exact ⟨trivial,trivial,v⟩
    · refine ⟨e,false,ok,c,?_⟩
      simp only [Separated,literal]
      exact ⟨trivial,trivial,v⟩

theorem canOnlySpendTwo {A B : Fin n → Duplex.Point} {W : Fin n → Fin n → List Bool}
    (h : n ≤ 2^l) (ex : Experiment l A B W) (i j : Fin n) {L : Set ℝ}
    {e : Edit} {y : Bool} (allowed : e.allowed L) (succ : Separated (W i j) e y) :
    e.cost = 2 := by
  have u := ex.bands i j
  have q : InRange l (1/10) := by
    rw [InRange,sub_self,abs_zero]
    linarith [(noiseLaw l).1]
  have turns : Turn (shift y) := by cases y <;> simp [shift,Turn]
  simp only [Separated,literal] at succ
  exact (sound h u.1 u.2 q L e (shift y) allowed turns succ.2.2).1

theorem realization (h : n ≤ 2^l) :
    ∃ (A B : Fin n → Duplex.Point) (W : Fin n → Fin n → List Bool),
    Experiment l A B W ∧
    (∀ i j, (W i j).length = 28*(l+54)) ∧
    (∀ i j (L : Set ℝ), Achieves (W i j) L ↔ live L A i ∨ live L B j) ∧
    (∀ (P Q : Finset (Fin n)) (m : ℕ),
      (∃ L : Finset ℝ, L.card ≤ m ∧ PairMenu L A B P Q) ↔ (P ∪ Q).card ≤ m) ∧
    (∀ (P Q : Finset (Fin n)) (i j : Fin n),
      Achieves (W i j) (dial l P Q) ↔ i ∈ P ∨ j ∈ Q) ∧
    ∀ i j (L : Set ℝ) (e : Edit) (y : Bool),
      e.allowed L → Separated (W i j) e y → e.cost=2 := by
  obtain ⟨A,B,W,ex⟩ := twoRoles h
  refine ⟨A,B,W,ex,fun i j => (ex.2.2 i j).1,?_,ex.exact h,?_,?_⟩
  · intro i j L
    rw [literalHit,ex.score h]
  · intro P Q i j
    rw [literalHit,ex.arc h]
  · exact fun i j _ _ _ => canOnlySpendTwo h ex i j

end Coedit
