import Geometry.Plans
/-! A hard region. Groups must be split, one label at a time may be
    peeled off inside a final group, and each unused tag bit contributes.
    Potential at the start is 63 * 2^(511+4). A leaf has at most 2. -/
namespace Twenty
open Finset Prices

def topTag : Tag := fun _ => true
def lowerBit (k : Fin 4) : Tag := fun i => decide (i ≠ k)
def valid (J : Finset (Fin 4)) (t : Tag) := t = topTag ∨ ∃ k ∈ J, t = lowerBit k
def principalAt (i : Chan) (x : Lab) (t : Tag) : W := world (some i,t) (some x) false
def region (S : Finset W) (G : Finset Chan) (X : Finset Lab) (J : Finset (Fin 4)) :=
  ∀ i ∈ G, ∀ x ∈ X, ∀ t, valid J t → principalAt i x t ∈ S
def power (G : Finset Chan) (X : Finset Lab) (J : Finset (Fin 4)) :=
  G.card * 2^(X.card+J.card)

theorem valid_ne {J t} (h : valid J t) : t ≠ Budget.zero := by
  rcases h with rfl|⟨k,_,rfl⟩
  · intro e; cases congrFun e 0
  · intro e
    have b := congrFun e 0
    have c := congrFun e 1
    simp [lowerBit,Budget.zero] at b c
    exact (by decide : (0 : Fin 4) ≠ 1) (b.trans c.symm)

theorem valid_drop {J : Finset (Fin 4)} {t : Tag} {k}
    (h : valid (J.erase k) t) : valid J t ∧ t k = true := by
  rcases h with rfl|⟨j,v,rfl⟩
  · exact ⟨Or.inl rfl,rfl⟩
  obtain ⟨n,hj⟩ := mem_erase.mp v
  exact ⟨Or.inr ⟨j,hj,rfl⟩,by simp [lowerBit,Ne.symm n]⟩

theorem apart {i j : Chan} {x y : Lab} {s t : Tag}
    (h : principalAt i x s = principalAt j y t) : i=j ∧ x=y ∧ s=t := by
  simpa [principalAt,world,and_assoc] using h

theorem leaf_power {S G X J} (h : region S G X J) (p : G.Nonempty)
    (w : X.Nonempty) (tiny : S.card ≤ 1) : power G X J ≤ 2 := by
  obtain ⟨i,hi⟩ := p
  obtain ⟨x,hx⟩ := w
  have id := card_le_one.mp tiny
  have a : G.card ≤ 1 := by
    apply card_le_one.mpr
    intro j hj k hk
    exact (apart (id _ (h j hj x hx _ (.inl rfl)) _ (h k hk x hx _ (.inl rfl)))).1
  have b : X.card ≤ 1 := by
    apply card_le_one.mpr
    intro y hy z hz
    exact (apart (id _ (h i hi y hy _ (.inl rfl)) _ (h i hi z hz _ (.inl rfl)))).2.1
  have c : J = ∅ := by
    by_contra n
    obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr n
    have e := (apart (id _ (h i hi x hx _ (.inl rfl)) _
      (h i hi x hx _ (.inr ⟨j,hj,rfl⟩)))).2.2
    have := congrFun e j
    simp [topTag,lowerBit] at this
  unfold power
  rw [c,card_empty,add_zero]
  exact (Nat.mul_le_mul a (Nat.pow_le_pow_right (by decide : 0<2) b))

theorem half_groups (G : Finset Chan) (p : G.Nonempty) (f : Chan → Bool) :
    ∃ (H : Finset Chan) (a : Bool), H ⊆ G ∧ H.Nonempty ∧ G.card ≤ 2*H.card ∧
      ∀ i ∈ H, f i=a := by
  let K := fun b => G.filter fun i => f i=b
  have h : (K false).card + (K true).card = G.card :=
    total_parts (fun i (_ : Unit) => f i) G () false
  have g := card_pos.mpr p
  have v : ∃ a, G.card ≤ 2*(K a).card := by
    by_cases t : G.card ≤ 2*(K false).card
    · exact ⟨false,t⟩
    · exact ⟨true,by omega⟩
  obtain ⟨a,b⟩ := v
  exact ⟨K a,a,filter_subset _ _,card_pos.mp (by omega),b,fun _ z => (mem_filter.mp z).2⟩

theorem thin_subset (X : Finset Lab) (p : X.Nonempty) (c : Bool) (e : Option Lab) :
    ∃ (Y : Finset Lab) (a : Bool), Y ⊆ X ∧ Y.Nonempty ∧ X.card ≤ Y.card+1 ∧
      ∀ x ∈ Y, (c ^^ decide (some x=e))=a := by
  cases e with
  | none => exact ⟨X,c,Subset.rfl,p,by omega,fun _ _ => by simp⟩
  | some i =>
    by_cases h : (X.erase i).Nonempty
    · exact ⟨X.erase i,c,erase_subset _ _,h,by
        have := pred_card_le_card_erase (s:=X) (a:=i); omega,
        fun x hx => by simp [(mem_erase.mp hx).1]⟩
    exact ⟨X,!c,Subset.rfl,p,by omega,fun x hx => by
      have n : x=i := by by_contra e; exact h ⟨x,mem_erase.mpr ⟨e,hx⟩⟩
      simp [n]⟩

theorem turn_power {G H : Finset Chan} {X Y : Finset Lab} {J K : Finset (Fin 4)}
    (h : G.card ≤ H.card) (r : X.card + J.card ≤ Y.card + K.card + 1) :
    power G X J ≤ 2*power H Y K := by
  unfold power
  apply le_trans (Nat.mul_le_mul h (Nat.pow_le_pow_right (by decide : 0<2) r))
  rw [pow_succ]; apply le_of_eq; ring

theorem halve_power {G H : Finset Chan} {X : Finset Lab} {J : Finset (Fin 4)}
    (h : G.card ≤ 2*H.card) :
    power G X J ≤ 2*power H X J := by
  unfold power
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ h

theorem on_region (d : Design) {J : Finset (Fin 4)} (i j : Chan) (x : Lab) (t : Tag)
    (ht : valid J t) (g : Gate) :
    table d true (principalAt i x t) (wire j g) =
      (decide (i=j) && (side g && support x g)) := by
  have p := valid_ne ht
  simp only [principalAt,at_gate,raw,Bool.xor_false]
  cases side g <;> simp [live,p]

#print axioms leaf_power
end Twenty
