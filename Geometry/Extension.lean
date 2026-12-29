import Geometry.Next
namespace SumDial
open Alternating

def extended (m u : ℕ) : ℕ :=
  if u ≤ turn m then paint m u else color (bit (m+1))

def finish (m z i : ℕ) : ℕ := if i ≤ m then turn i else z

theorem mirrored (m u : ℕ) (pos : 0 < u) (hu : u ≤ turn m)
    (no : extended m u ≠ color (bit (m+1))) :
    paint m (turn m-u) ≠ color (bit m) := by
  rw [extended,if_pos hu,bit.eq_2 m] at no
  by_cases e : u = turn m
  · rw [e,Nat.sub_self]
    cases bit m <;> simp [paint,color]
  have h := size m
  have i : u-1 < (core m).length := by omega
  have j : turn m-u-1 < (core m).length := by omega
  have a := opposite m (u-1) i
  have b : (core m)[u-1] = !(core m)[turn m-u-1] := by
    simpa only [show (core m).length-1-(u-1)=turn m-u-1 by omega] using a
  have p := atCore (le_refl m) i
  have q := atCore (le_refl m) j
  rw [show u-1+1=u by omega] at p
  rw [show turn m-u-1+1=turn m-u by omega] at q
  rw [p,b] at no
  rw [q]
  generalize (core m)[turn m-u-1] = x at *
  generalize bit m = y at no ⊢
  cases x <;> cases y <;> simp [color] at *

theorem extBound {m u} (no : extended m u ≠ color (bit (m+1))) : u ≤ turn m := by
  by_contra hn
  simp [extended,hn] at no

theorem extForced (m z : ℕ) (lt : turn m < z) (ok : allowed m z) :
    Forces 2 (extended m) (color (bit (m+1))) z := by
  apply ofPairs (by cases bit (m+1) <;> simp [extended,paint,color])
  intro u v h
  by_contra bad
  have hu : extended m u ≠ color (bit (m+1)) := fun e => bad (.inl e)
  have hv : extended m v ≠ color (bit (m+1)) := fun e => bad (.inr e)
  have p := extBound hu
  have q := extBound hv
  rcases ok with gt|⟨j,jm,b,e⟩
  · omega
  have r := pairs jm.le (turn m-u) (turn m-v) (by omega)
  rw [b] at r
  exact mirrored m v (by omega) q hv (r.resolve_left (mirrored m u (by omega) p hu))

theorem turnMono (i m : ℕ) (h : i ≤ m) : turn i ≤ turn m := by
  induction m with
  | zero => rw [show i=0 by omega]
  | succ m ih =>
    by_cases e : i ≤ m
    · exact (ih e).trans (inc m).le
    · rw [show i=m+1 by omega]

theorem extend (m z : ℕ) (lt : turn m < z) (ok : allowed m z) :
    Walk (m+1) (extended m) (fun j => color (bit j)) (finish m z) where
  blank := by simp [extended,paint]
  nonzero := by simp [finish,turn]
  positive i _ := by cases bit i <;> simp [color]
  inc i hi := by
    by_cases h : i < m
    · simpa [finish,h.le,show i+1 ≤ m from h] using inc i
    · have e : i=m := by omega
      subst i
      simp [finish,lt,show ¬m+1 ≤ m by omega]
  change i _ := by rw [bit.eq_2 i]; cases bit i <;> decide
  forced i hi := by
    by_cases e : i ≤ m
    · rw [finish,if_pos e]
      apply ofPairs (by cases bit i <;> simp [extended,paint,color])
      intro u v h
      have := turnMono i m e
      rw [extended,extended,if_pos (by omega),if_pos (by omega)]
      exact pairs e u v h
    · rw [show i=m+1 by omega,finish,if_neg (by omega)]
      exact extForced m z lt ok

theorem spectrum (m z : ℕ) (lt : turn m < z) :
    (∃ f c s, Walk (m+1) f c s ∧ s m = turn m ∧ s (m+1) = z) ↔ allowed m z := by
  constructor
  · rintro ⟨f,c,s,w,e,r⟩
    exact r ▸ w.allowedNext m (by omega) e
  · intro ok
    exact ⟨_,_,_,extend m z lt ok,by simp [finish],by simp [finish]⟩


theorem allowSecond (m : ℕ) : allowed m (turn (m+1)+gap (m+1)) := by
  match m with
  | 0 => exact .inl (by decide)
  | 1 => exact .inl (by decide)
  | 2 => exact .inl (by decide)
  | 3 => exact .inl (by decide)
  | i+4 =>
    refine .inr ⟨i,by omega,?_,?_⟩
    · rw [show bit (i+4) = bit (i+2) from bitPeriod (i+2),bitPeriod]
    · change turn i + (turn (i+5)+gap (i+5)) = 2*turn (i+4)
      have p : turn (i+2)+turn (i+5) = 2*turn (i+4) := turnBack (i+2)
      have q : gap (i+5) = turn (i+1)+3 := gap.eq_5 (i+1)
      have := turnRec i
      omega

theorem gapPositive (i : ℕ) : 0 < gap i := by
  match i with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | i+4 => rw [gap.eq_5];omega

theorem secondSharp (m : ℕ) :
    ∃ f c s, Walk (m+1) f c s ∧ s m = turn m ∧ s (m+1) = turn (m+1)+gap (m+1) :=
  (spectrum _ _ ((inc m).trans_le (Nat.le_add_right _ _))).mpr (allowSecond m)

theorem firstTwo (m : ℕ) :
    (∃ f c s, Walk (m+1) f c s ∧ s (m+1) = turn (m+1)) ∧
    (∃ f c s, Walk (m+1) f c s ∧ s (m+1) = turn (m+1)+gap (m+1)) ∧
    (0 < gap (m+1)) ∧
    (∀ f c s, Walk (m+1) f c s →
       s (m+1) = turn (m+1) ∨ turn (m+1)+gap (m+1) ≤ s (m+1)) := by
  obtain ⟨f,c,s,w,_,e⟩ := secondSharp m
  exact ⟨⟨_,_,_,build (m+1),rfl⟩,⟨f,c,s,w,e⟩,gapPositive _,fun _ _ _ v => v.second _ le_rfl⟩

#print axioms spectrum
#print axioms firstTwo
end SumDial
