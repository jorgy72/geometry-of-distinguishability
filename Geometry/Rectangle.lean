import Geometry.Tokens
open Real
noncomputable section
namespace Duplex
/-! From ten finite cells to a target rectangle for every real pair. -/
def returns (p q : ℝ) := ∃ (w : List Bool) (a b : ℝ), w ≠ [] ∧ R a b ∧ replay w (a,b) = (p,q)

def tile (p q m n u v : ℝ) :=
  m/1000000 ≤ (p-q)/2 ∧ (p-q)/2 ≤ n/1000000 ∧
  u/1000000 ≤ (p+q)/2 ∧ (p+q)/2 ≤ v/1000000

theorem accept {p q : ℝ} {b : Cell} {w : List Bool}
    (t : certified b w = true) (e : w ≠ []) (d : Represents b p q) : returns p q := by
  obtain ⟨x,y,a,r⟩ := certified_sound w t d
  exact ⟨w,x,y,e,a,r⟩

theorem use0 {p q : ℝ} (t : tile p q 0 225 240609 240611) :
    returns p q := by
  apply accept witness0 (by decide)
  unfold tile at t
  simp only [Represents,cell0,code,abs_le]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith

theorem use1 {p q : ℝ} (t : tile p q 225 375 240609 240611) :
    returns p q := by
  apply accept witness1 (by decide)
  unfold tile at t
  simp only [Represents,cell1,code,abs_le]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith

theorem use2 {p q : ℝ} (t : tile p q 375 450 240609 240611) :
    returns p q := by
  apply accept witness2 (by decide)
  unfold tile at t
  simp only [Represents,cell2,code,abs_le]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith

theorem use3 {p q : ℝ} (t : tile p q 450 525 240609 240611) :
    returns p q := by
  apply accept witness3 (by decide)
  unfold tile at t
  simp only [Represents,cell3,code,abs_le]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith

theorem use4 {p q : ℝ} (t : tile p q 525 675 240609 240611) :
    returns p q := by
  apply accept witness4 (by decide)
  unfold tile at t
  simp only [Represents,cell4,code,abs_le]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith

theorem use5 {p q : ℝ} (t : tile p q 0 675 240611 240619) :
    returns p q := by
  apply accept witness5 (by decide)
  unfold tile at t
  simp only [Represents,cell5,code,abs_le]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith

theorem use6 {p q : ℝ} (t : tile p q 675 900 240609 240611) :
    returns p q := by
  apply accept witness6 (by decide)
  unfold tile at t
  simp only [Represents,cell6,code,abs_le]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith

theorem use7 {p q : ℝ} (t : tile p q 900 1050 240609 240611) :
    returns p q := by
  apply accept witness7 (by decide)
  unfold tile at t
  simp only [Represents,cell7,code,abs_le]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith

theorem use8 {p q : ℝ} (t : tile p q 1050 1200 240609 240611) :
    returns p q := by
  apply accept witness8 (by decide)
  unfold tile at t
  simp only [Represents,cell8,code,abs_le]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith

theorem use9 {p q : ℝ} (t : tile p q 675 1200 240611 240619) :
    returns p q := by
  apply accept witness9 (by decide)
  unfold tile at t
  simp only [Represents,cell9,code,abs_le]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith

theorem positive_tile {p q : ℝ} (t : R p q) (m : 0 ≤ (p-q)/2) : returns p q := by
  obtain ⟨ab,l,h⟩ := t
  have r := (abs_le.mp ab).2
  by_cases a : (p+q)/2 ≤ 240611/1000000
  ·
    by_cases e0 : (p-q)/2 ≤ 225/1000000
    · exact use0 ⟨by linarith,e0,by linarith,by linarith⟩
    by_cases e1 : (p-q)/2 ≤ 375/1000000
    · exact use1 ⟨by linarith,e1,by linarith,by linarith⟩
    by_cases e2 : (p-q)/2 ≤ 450/1000000
    · exact use2 ⟨by linarith,e2,by linarith,by linarith⟩
    by_cases e3 : (p-q)/2 ≤ 525/1000000
    · exact use3 ⟨by linarith,e3,by linarith,by linarith⟩
    by_cases e4 : (p-q)/2 ≤ 675/1000000
    · exact use4 ⟨by linarith,e4,by linarith,by linarith⟩
    by_cases e6 : (p-q)/2 ≤ 900/1000000
    · exact use6 ⟨by linarith,e6,by linarith,by linarith⟩
    by_cases e7 : (p-q)/2 ≤ 1050/1000000
    · exact use7 ⟨by linarith,e7,by linarith,by linarith⟩
    · exact use8 ⟨by linarith,by linarith,by linarith,by linarith⟩
  · by_cases e : (p-q)/2 ≤ 675/1000000
    · exact use5 ⟨by simpa using m,e,by linarith,h⟩
    · exact use9 ⟨by linarith,r,by linarith,h⟩

theorem swap_replay (w : List Bool) (p q : ℝ) :
    replay (w.map Bool.not) (q,p) = (replay w (p,q)).swap := by
  induction w with
  | nil => rfl
  | cons e w ih =>
    rw [List.map_cons,replay,replay,ih,Bool.not_not]
    rfl

theorem return_word {p q : ℝ} (t : R p q) : returns p q := by
  by_cases l : 0 ≤ (p-q)/2
  · exact positive_tile t l
  have turn (x y : ℝ) (a : R x y) : R y x := by
    rwa [R,show (y-x)/2 = -((x-y)/2) by ring,abs_neg,add_comm]
  obtain ⟨w,x,y,ne,h,e⟩ := positive_tile (turn _ _ t) (by linarith)
  refine ⟨w.map Bool.not,y,x,by simpa using ne,turn _ _ h,?_⟩
  rw [swap_replay,e]
  rfl

#print axioms return_word
end Duplex
