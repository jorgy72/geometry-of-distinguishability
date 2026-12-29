import Geometry.Scores
import Geometry.Floor

/-! A simultaneous, unconditional finite separation. -/
namespace Twenty
open Finset Prices Budget
open scoped Classical

def depth (A : W → Test → Bool) (n : ℕ) : Prop :=
  Tree A univ n ∧ ∀ k, Tree A univ k → n ≤ k

def fixed (A : W → Test → Bool) (n : ℕ) : Prop :=
  (∃ C, Panel A C ∧ C.card = n) ∧ ∀ C, Panel A C → n ≤ C.card

def fair (A : W → Test → Bool) : Prop :=
  Distinct A ∧ (∀ q, ∑ w, Twin.yes (A w q) = 524288) ∧
  ∀ p q a, (∀ w, A w p = (A w q ^^ a)) → p=q ∧ a=false

noncomputable def points (A : W → Test → Bool) (u : Strategy W Test 20) : ℕ :=
  #{w | output A w u = w}

def Witness (A B : W → Test → Bool) : Prop :=
  fair A ∧ fair B ∧ law 2 A B ∧ law 2 (flip A) (flip B) ∧
  depth A 20 ∧ depth B 520 ∧ fixed A 577 ∧ fixed B 32140 ∧
  (∃ u : Strategy W Test 20, ∀ w, output A w u = w) ∧
  (∃ v : Strategy W Test 20, 87576 ≤ points B v) ∧
  ∀ v : Strategy W Test 20, points B v ≤ 87924

theorem specified (d : Design) : Witness (table d false) (table d true) := by
  obtain ⟨C,cp,cs⟩ := panel_a d
  obtain ⟨D,dp,ds⟩ := panel_b d
  exact ⟨⟨fixed_distinct d cp,balanced d false,simple d false⟩,
    ⟨fixed_distinct d dp,balanced d true,simple d true⟩,
    rows d,columns d,
    ⟨easy d,fun _ => easy_min d⟩,⟨difficult d,fun _ => difficult_min d⟩,
    ⟨⟨C,cp,le_antisymm cs (min_panel_a d cp)⟩,fun _ => min_panel_a d⟩,
    ⟨⟨D,dp,le_antisymm ds (min_panel_b d dp)⟩,fun _ => min_panel_b d⟩,
    perfect d,twenty_lower d,twenty_upper d⟩

theorem result :
    Fintype.card W = 1048576 ∧ Fintype.card Test = 36925256 ∧
    ∃ A B, Witness A B := by
  obtain ⟨d⟩ := design_exists
  exact ⟨wsize,qsize,table d false,table d true,specified d⟩

#print axioms specified
#print axioms result
end Twenty
