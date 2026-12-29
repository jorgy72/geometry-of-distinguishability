import Geometry.Plans

/-! Efficient detection of a label, a marker and the pad using
    singleton and co-singleton answers. -/
namespace Twenty
open Finset Prices
open scoped Classical

structure Palette where
  labels : Finset Lab
  color : Lab → Bool
  ample : ∀ (c : Bool) (x y : Lab), ∃ i ∈ labels, i ≠ x ∧ i ≠ y ∧ color i = c
  last : Lab
  outside : last ∉ labels

def Allowed (p : Palette) : Option Lab → Prop
  | none => True
  | some x => x ∈ p.labels ∨ x = p.last

theorem two_colors (C : Finset Lab) (e : Lab) (h : 6 ≤ C.card) (ne : e ∉ C) :
    ∃ p : Palette, p.labels=C ∧ p.last=e := by
  obtain ⟨R,sub,w⟩ := exists_subset_card_eq (show 3 ≤ C.card by omega)
  refine ⟨⟨C,fun i => decide (i ∈ R),?_,e,ne⟩,rfl,rfl⟩
  intro c x y
  have g : ({x,y} : Finset Lab).card ≤ 2 := card_le_two
  cases c with
  | true =>
    obtain ⟨i,hi,z⟩ := exists_mem_not_mem_of_card_lt_card
      (show ({x,y} : Finset Lab).card < R.card by omega)
    simp only [mem_insert,mem_singleton,not_or] at z
    exact ⟨i,sub hi,z.1,z.2,by simp [hi]⟩
  | false =>
    have am : 3 ≤ (C \ R).card := by rw [card_sdiff sub]; omega
    obtain ⟨i,hi,z⟩ := exists_mem_not_mem_of_card_lt_card
      (show ({x,y} : Finset Lab).card < (C \ R).card by omega)
    simp only [mem_insert,mem_singleton,not_or] at z
    obtain ⟨ic,ir⟩ := mem_sdiff.mp hi
    exact ⟨i,ic,z.1,z.2,by simp [ir]⟩

theorem large_palette :
    ∃ p : Palette, p.labels.card=510 ∧ ∀ x, Allowed p x := by
  let e : Lab := point 0
  have h : (univ.erase e).card=510 := by
    rw [card_erase_of_mem (mem_univ e),card_univ,lsize]
  obtain ⟨p,l,r⟩ := two_colors (univ.erase e) e (by omega) (by simp)
  refine ⟨p,l ▸ ?_,?_⟩
  · exact h
  · rintro (_|x)
    · trivial
    · change x ∈ p.labels ∨ x=p.last
      rw [l,r]
      by_cases t : x=e <;> simp [t]

theorem short_palette : ∃ p : Palette, p.labels.card=10 := by
  let e : Lab := point 0
  have h : (univ.erase e).card=510 := by
    rw [card_erase_of_mem (mem_univ e),card_univ,lsize]
  obtain ⟨C,s,k⟩ := exists_subset_card_eq (show 10 ≤ (univ.erase e).card by omega)
  obtain ⟨p,l,_⟩ := two_colors C e (by omega) (fun he => (mem_erase.mp (s he)).1 rfl)
  exact ⟨p,by rw [l,k]⟩

def coded (p : Palette) (i : Lab) : Option Lab → Bool
  | none => true
  | some x => decide (x=i) ^^ p.color i

theorem genuinely_varies (p : Palette) (x : Lab) (z : Bool) (c : Bool)
    (h : ∀ i ∈ p.labels, (coded p i (some x) ^^ z) = c) : False := by
  obtain ⟨i,hi,ne,_,f⟩ := p.ample false x x
  obtain ⟨k,hk,nk,_,t⟩ := p.ample true x x
  have s := Bool.xor_left_inj.mp ((h i hi).trans (h k hk).symm)
  simp [coded,f,t,Ne.symm ne,Ne.symm nk] at s

theorem code_inj (p : Palette) {u v : Option Lab} (hu : Allowed p u)
    (hv : Allowed p v) {z w : Bool}
    (h : ∀ i ∈ p.labels, (coded p i u ^^ z) = (coded p i v ^^ w)) :
    u=v ∧ z=w := by
  rcases u with _|x <;> rcases v with _|y
  · obtain ⟨i,hi,_⟩ := p.ample true p.last p.last
    exact ⟨rfl,Bool.xor_right_inj.mp (h i hi)⟩
  · exact (genuinely_varies p y w (true ^^ z) (fun i hi => (h i hi).symm)).elim
  · exact (genuinely_varies p x z (true ^^ w) h).elim
  · obtain ⟨i,hi,ni,mi,_⟩ := p.ample false x y
    have a : z=w := by simpa [coded,Ne.symm ni,Ne.symm mi] using h i hi
    subst w
    refine ⟨congrArg some ?_,rfl⟩
    have same (j) (hj : j ∈ p.labels) : x=j ↔ y=j := by
      have r := Bool.xor_left_inj.mp (Bool.xor_left_inj.mp (h j hj))
      simpa using r
    rcases hu with hx|hx
    · exact ((same x hx).mp rfl).symm
    rcases hv with hy|hy
    · exact (same y hy).mpr rfl
    exact hx.trans hy.symm

def stripe (p : Palette) (j : Chan) (i : Lab) : Test :=
  wire j (sparse i (p.color i))

variable (d : Design)

theorem stripe_read (p : Palette) {a : Addr} {j : Chan}
    (on : live j false a = true) (x : Option Lab) (z : Bool) (i : Lab) :
    table d true (world a x z) (stripe p j i) = (coded p i x ^^ z) := by
  cases x
  · rfl
  · simp [stripe,sparse,raw,side,baseline,support,thin,on,coded]

theorem stripe_id (p : Palette) {a : Addr} {j : Chan} (on : live j false a = true)
    {u v : W} (hu : address u = a) (hv : address v = a)
    (xu : Allowed p (name u)) (xv : Allowed p (name v))
    (h : ∀ i ∈ p.labels, table d true u (stripe p j i) = table d true v (stripe p j i)) :
    u=v := by
  have e (i) (hi : i ∈ p.labels) :
      (coded p i (name u) ^^ pad u) = (coded p i (name v) ^^ pad v) := by
    rw [← stripe_read d p on,← stripe_read d p on]
    exact (show table d true (world a (name u) (pad u)) (stripe p j i) =
      table d true (world a (name v) (pad v)) (stripe p j i) from by
        convert h i hi using 2
        · rw [← hu]; rfl
        · rw [← hv]; rfl)
  obtain ⟨x,z⟩ := code_inj p xu xv e
  change world (address u) (name u) (pad u) = world (address v) (name v) (pad v)
  rw [hu,hv,x,z]

theorem stripe_plan (p : Palette) {a : Addr} {R : Finset W}
    (ha : ∀ w ∈ R, address w = a) (ok : ∀ w ∈ R, Allowed p (name w)) :
    Tree (table d true) R p.labels.card := by
  obtain ⟨j,on⟩ := exists_plus a
  exact plan _ _ (stripe p j) _ (fun u hu v hv =>
    stripe_id d p on (ha u hu) (ha v hv) (ok u hu) (ok v hv))

theorem difficult : Tree (table d true) univ 520 := by
  obtain ⟨p,h,ok⟩ := large_palette
  apply start d true univ 510
  intro a R _ ha
  rw [← h]
  exact stripe_plan d p ha (fun _ _ => ok _)

#print axioms difficult
end Twenty
