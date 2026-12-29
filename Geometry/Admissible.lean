import Geometry.Menus

/-! Every one of the 36,925,256 tests has the required form on
    both difficult classes of principal states of table B. -/
namespace Twenty
open Finset Budget

theorem exceptional (g : Gate) :
    ∃ (c : Bool) (e : Option Lab), ∀ x : Lab,
      (side g && support x g) = (c ^^ decide (some x = e)) := by
  cases h : side g
  · exact ⟨false,none,fun _ => by simp⟩
  obtain ⟨(_|⟨l,b⟩),s⟩ := negative g h
  · exact ⟨true,none,fun x => by simp [s,thin]⟩
  · exact ⟨b,some l,fun x => by simp [s,thin,Bool.xor_comm]⟩

theorem gated {X : Type} [DecidableEq X] (g : Gate) (k : X) :
    ∃ (f : X → Bool) (e : Option (X × Lab)), ∀ (i : X) (x : Lab),
      (decide (i=k) && (side g && support x g)) =
        (f i ^^ decide (some (i,x) = e)) := by
  obtain ⟨b,(_|l),r⟩ := exceptional g
  · exact ⟨fun i => decide (i=k) && b,none,fun i x => by simp [r]⟩
  · refine ⟨fun i => decide (i=k) && b,some (k,l),?_⟩
    intro i x
    by_cases h : i=k <;> simp [r,h]

theorem simulate {X : Type} [DecidableEq X] (d : Design) (f : X → Option Chan)
    (R : Tag → Prop)
    (adm : ∀ j : Chan, ∃ k : X, ∀ i t, R t → ∀ s : Bool,
      live j s (f i,t) = (decide (i=k) && !s)) :
    ∀ p, ∃ q, ∀ w : Part X Lab, R w.2 →
      table d true (includeAt f w) p = Tags.play oracle w q := by
  rintro ((k|k)|(_|⟨j,g⟩))
  · exact ⟨.inl (.inl (fun i => bits (f i) k)),fun _ _ => rfl⟩
  · exact ⟨.inr k,fun _ _ => rfl⟩
  · refine ⟨.inl (.inr (fun _ => false,none)),?_⟩
    rintro ⟨⟨i,x,z⟩,t⟩ _
    simp [Tags.play,oracle,table,pad,includeAt]
  · obtain ⟨k,h⟩ := adm j
    obtain ⟨a,e,v⟩ := gated g k
    refine ⟨.inl (.inr (a,e)),?_⟩
    rintro ⟨⟨i,x,z⟩,t⟩ ht
    change ((live j (true ^^ side g) (f i,t) && support x g) ^^ z) =
      ((a i ^^ decide (some (i,x) = e)) ^^ z)
    rw [h i t ht]
    simp only [Bool.true_xor,Bool.not_not,Bool.and_assoc,v]

theorem fits (d : Design) : Shape (table d true) := by
  constructor
  · apply simulate d some (fun t => t ≠ zero)
    intro j
    refine ⟨j,?_⟩
    intro i t ht s; cases s <;> simp [live,ht]
  · intro p
    have h : ∀ j : Chan, ∃ k : Unit, ∀ i t, True → ∀ s : Bool,
        live j s (only i,t) = (decide (i=k) && !s) := by
      intro j
      exact ⟨(),fun i t _ s => by simp [live,only]⟩
    obtain ⟨q,a⟩ := simulate d only (fun _ => True) h p
    exact ⟨q,fun w => a w trivial⟩

open scoped Classical
set_option maxRecDepth 4096 in
theorem twenty_upper (d : Design) (u : Strategy W Test 20) :
    #{i | output (table d true) i u = i} ≤ 87924 := by
  have v := upper (d:=16) (fits d) (count_hits (table d true) u)
  rw [csize,lsize] at v
  exact v.trans (by decide)

#print axioms fits
#print axioms twenty_upper
end Twenty
