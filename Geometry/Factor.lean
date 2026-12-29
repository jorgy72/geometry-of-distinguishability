import Geometry.Literal
/-! Tests at the nominal threshold factor into two tests of one projection. -/
open Real
noncomputable section
namespace Coedit
variable {n l : ℕ}

def Uses (L : Set ℝ) (p q : ℝ) :=
  ∃ x ∈ L, |x| ≤ 1 ∧ ∃ t, Turn t ∧ q+T ≤ Duplex.h*x+t ∧ Duplex.h*x+t ≤ p-T

def FreeHit (w : List Bool) (L : Set ℝ) :=
  ∃ e : Edit, ∃ t : ℝ, e.allowed L ∧ e.cost ≤ 2 ∧ Turn t ∧
    Cross (1/10) (response w e t true) (response w e t false)

theorem Turn.eq {t : ℝ} (r : Turn t) : |t|=T ∧ |tanh t|=g := by
  rw [Dials.abs_tanh]
  have e : |t|=T := by
    rcases r with d|d
    · rw [d,abs_of_pos Tpos]
    · rw [d,abs_neg,abs_of_pos Tpos]
  rw [e]
  exact ⟨rfl,rfl⟩

theorem factorOne {L : Set ℝ} {p q x z t : ℝ}
    (a : NearT p q) (w : Legal L (some x)) (b : Small z) (r : Turn t)
    (o : Cross g (score p (Duplex.h*x) z t) (score q (Duplex.h*x) z t)) :
    Uses L p q := by
  have e : Pass p q (Duplex.h*x) z t := by
    rw [Pass,r.eq.2]
    rcases o with h|⟨u,v⟩
    · exact h
    · exfalso
      unfold score at u v
      linarith [(span a b r).1,gpos]
  have g0 := projection e
  unfold Window at g0
  rw [r.eq.1] at g0
  exact ⟨x,w.1,w.2,t,r,g0⟩

theorem passOne {L : Set ℝ} {p q : ℝ} (u : Uses L p q) :
    ∃ x ∈ L, |x| ≤ 1 ∧ ∃ t, Turn t ∧
      g ≤ score p (Duplex.h*x) (Duplex.h*x) t ∧
      score q (Duplex.h*x) (Duplex.h*x) t ≤ -g := by
  obtain ⟨x,hx,w,t,r,s⟩ := u
  have pass := (diagonal p q (Duplex.h*x) t).mpr (by
    rw [Window,r.eq.1];exact s)
  rw [Pass,r.eq.2] at pass
  exact ⟨x,hx,w,t,r,pass⟩

theorem normalization : 1/10/gain=g := by
  rw [div_eq_iff gainPositive.ne']
  exact (mul_div_cancel₀ _ gpos.ne').symm

theorem factor {L : Set ℝ} {w : List Bool}
    (r : NearT (sideA w true) (sideA w false))
    (s : NearT (sideB w true) (sideB w false)) :
    FreeHit w L ↔ Uses L (sideA w true) (sideA w false) ∨
                  Uses L (sideB w true) (sideB w false) := by
  constructor
  · rintro ⟨⟨x,y,u⟩,t,⟨hx,hy,hz⟩,_,a,k⟩
    have d := scaledCross k
    rw [normalization] at d
    have e : |u.getD 0| ≤ 1 := by
      cases u with
      | none => simp
      | some _ => exact hz.2
    simp only [test] at d
    cases x with
    | none =>
      cases y with
      | none =>
        exact (twoNatural r s (smallH e) a (by linarith) d).elim
      | some _ => exact Or.inl (factorOne r hy (smallH e) a d)
    | some x =>
      cases y with
      | none =>
        have v := d.flip
        simp only [after,score_swap (Duplex.h*x),neg_neg] at v
        exact Or.inr (factorOne s hx (smallH e) a.neg v)
      | some _ =>
        simp only [after,Cross] at d
        rcases d with ⟨u,v⟩|⟨u,v⟩ <;> exfalso <;> linarith [gpos]
  · rintro (h|h)
    · obtain ⟨x,hx,b,t,d,p⟩ := passOne h
      rw [← normalization] at p
      have j := unscale p
      exact ⟨press true x,t,⟨trivial,⟨hx,b⟩,⟨hx,b⟩⟩,le_rfl,d,Or.inl j⟩
    · obtain ⟨x,hx,b,t,d,p⟩ := passOne h
      rw [← normalization] at p
      have j := unscale p
      refine ⟨press false x,-t,⟨⟨hx,b⟩,trivial,⟨hx,b⟩⟩,le_rfl,d.neg,Or.inr ?_⟩
      change gain*score (Duplex.h*x) (sideB w true) (Duplex.h*x) (-t) ≤ -(1/10) ∧
        1/10 ≤ gain*score (Duplex.h*x) (sideB w false) (Duplex.h*x) (-t)
      rw [score_swap,score_swap (Duplex.h*x) (sideB w false),neg_neg]
      constructor <;> linarith [j.1,j.2]

end Coedit
