import Mathlib.Algebra.Order.Ring.Int
import Geometry.FlagCore
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! A generic incidence realization of the certified coloring. The common
padding here can be larger than in the quantitative construction in Flags.
Multiplicities are integers, positive on every nonempty support.
-/
namespace Incomplete
open Finset
abbrev Mass := Menu → ℤ

theorem inverted (y : Mass) (n : ℕ) :
    ∃ w : Mass, ∀ A : Menu, A.card≤n → ∑ B ∈ A.powerset, w B = y A := by
  induction n with
  | zero =>
    refine ⟨y, fun A h => ?_⟩
    have e : A=∅ := card_eq_zero.mp (by omega)
    simp [e]
  | succ n ih =>
    obtain ⟨w,hw⟩ := ih
    let v : Mass := fun B => if B.card≤n then w B else y B - ∑ C ∈ B.powerset.erase B, w C
    refine ⟨v,fun A h => ?_⟩
    by_cases s : A.card≤n
    · rw [← hw A s]
      refine sum_congr rfl (fun B hb => ?_)
      exact if_pos (le_trans (card_le_card (mem_powerset.mp hb)) s)
    have m : A ∈ A.powerset := mem_powerset.mpr (Subset.refl A)
    rw [← sum_erase_add _ _ m]
    have e : ∑ B ∈ A.powerset.erase A, v B = ∑ B ∈ A.powerset.erase A, w B := by
      refine sum_congr rfl (fun B hb => ?_)
      obtain ⟨neq,p⟩ := mem_erase.mp hb
      have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp p,neq⟩)
      exact if_pos (by omega)
    rw [e]
    dsimp [v]
    rw [if_neg s]
    omega

def valid (U : Menu) (m : Mass) : Prop := m ∅=0 ∧ ∀ A ⊆ U, A.Nonempty → 0<m A

def hits (U : Menu) (m : Mass) (S : Menu) : ℤ :=
  ∑ A ∈ U.powerset, if Disjoint A S then 0 else m A

theorem hits_diff (U : Menu) (m : Mass) (S : Menu) :
    hits U m S = (∑ A ∈ U.powerset, m A) - ∑ A ∈ (U \ S).powerset, m A := by
  have e : U.powerset.filter (fun A => Disjoint A S) = (U \ S).powerset := by
    ext A; simp [subset_sdiff]
  unfold hits
  rw [← e, sum_filter, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : Disjoint i S <;> simp [h]

def signal (U : Menu) (f : Coloring) (V : Menu) : ℤ :=
  if V=∅ ∨ V=U then 0 else if f (U \ V) then 0 else 1

def base (U : Menu) (c : ℤ) (k : ℕ) : ℤ :=
  (2^U.card - 2^(U.card-k))*c

def top (U : Menu) (c : ℤ) (k : ℕ) : ℤ :=
  base U c k + if 0<k ∧ k<U.card then 1 else 0

def realizes (U : Menu) (m : Mass) (f : Coloring) (c : ℤ) : Prop :=
  valid U m ∧ ∀ S ⊆ U, hits U m S =
    base U c S.card + if 0<S.card ∧ S.card<U.card ∧ f S=false then 1 else 0

theorem uniformPad (U : Menu) (f : Coloring) :
    ∃ limit : ℤ, ∀ c : ℤ, limit ≤ c → ∃ m, realizes U m f c := by
  obtain ⟨w,hw⟩ := inverted (signal U f) U.card
  let z : ℤ := ∑ B ∈ U.powerset, |w B|
  refine ⟨z+2,fun c hc => ?_⟩
  let m : Mass := fun A => (if A=∅ then 0 else c) - w A
  have h0 : w ∅=0 := by simpa [signal] using hw ∅ (by simp)
  have pos : valid U m := by
    refine ⟨by simp [m,h0], fun A ha hn => ?_⟩
    have p : |w A| ≤ z := single_le_sum (f:=fun B => |w B|) (fun B _ => abs_nonneg _) (mem_powerset.mpr ha)
    dsimp [m]
    rw [if_neg hn.ne_empty]
    have q := le_abs_self (w A)
    omega
  have total (A : Menu) (ha : A ⊆ U) :
      ∑ B ∈ A.powerset, m B = ((2:ℤ)^A.card - 1)*c - signal U f A := by
    dsimp only [m]
    rw [sum_sub_distrib,hw A (card_le_card ha)]
    have eq : (∑ B ∈ A.powerset, if B=∅ then (0:ℤ) else c) =
          (∑ _B ∈ A.powerset, c) - ∑ B ∈ A.powerset, if B=∅ then c else 0 := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl (fun B _ => ?_)
      by_cases b : B=∅ <;> simp [b]
    rw [eq]
    simp only [sum_const,card_powerset,nsmul_eq_mul,Int.natCast_pow,Int.cast_ofNat]
    have hx : (∑ B ∈ A.powerset, if B=∅ then c else 0) = c := by
      rw [sum_eq_single_of_mem ∅ (by simp)]
      · simp
      · intro b _ hb; simp [hb]
    rw [hx];ring
  refine ⟨m,pos,fun S hs => ?_⟩
  rw [hits_diff,total _ (Subset.refl _),total _ sdiff_subset,card_sdiff hs]
  have su : signal U f U = 0 := by simp [signal]
  have sv : signal U f (U \ S) = if 0<S.card ∧ S.card<U.card ∧ f S=false then 1 else 0 := by
    have a : U \ S=∅ ↔ S.card=U.card := by
      rw [← card_eq_zero,card_sdiff hs];have := card_le_card hs;omega
    have b : U \ S=U ↔ S.card=0 := by
      constructor
      · intro e
        have q := congrArg Finset.card e
        rw [card_sdiff hs] at q
        have := card_le_card hs
        omega
      intro e;rw [card_eq_zero.mp e];simp
    have := card_le_card hs
    simp only [signal,a,b,sdiff_sdiff_eq_self hs]
    cases h : f S <;> simp only [Bool.false_eq_true, Bool.true_eq_false, and_true, and_false, if_true, if_false] <;> split_ifs <;> omega
  rw [su,sv,base]
  ring


theorem has_good {U : Menu} {f : Coloring} {k : ℕ}
    (h : count f U (List.replicate k false) ≠ 0) (hc : U.card=k+1)
    (j : ℕ) (hj : 0<j) (le : j≤k) :
    ∃ S ⊆ U, S.card=j ∧ f S=false := by
  induction k generalizing U with
  | zero => omega
  | succ k ih =>
    rw [List.replicate_succ,count] at h
    obtain ⟨a,ha,hh⟩ := exists_ne_zero_of_sum_ne_zero h
    have ca : (U.erase a).card=k+1 := by rw [card_erase_of_mem ha,hc];omega
    split at hh
    next eq =>
      by_cases m : j=k+1
      · exact ⟨U.erase a,erase_subset _ _,by omega,eq⟩
      obtain ⟨S,d,e,g⟩ := ih hh ca (by omega)
      exact ⟨S,Subset.trans d (erase_subset _ _),e,g⟩
    next => contradiction

def avail (U : Menu) (f : Coloring) : Prop :=
  ∀ j : ℕ, 0 < j → j < U.card → ∃ S ⊆ U, S.card=j ∧ f S=false

theorem Pair.avail_both {U : Menu} {x y : ℕ} {f g : Coloring}
    (H : Pair U x y f g) : avail U f ∧ avail U g := by
  have cc : 0<U.card := card_pos.mpr ⟨_,H.hx⟩
  have a : avail U f := by
    intro j hj le
    have q := H.wins.1
    unfold win at q
    exact has_good (by omega : count f U (List.replicate (U.card-1) false) ≠ 0)
      (by omega) j hj (by omega)
  refine ⟨a,fun j hj le => ?_⟩
  by_cases eq : j=U.card-1
  · exact ⟨U.erase x,erase_subset _ _,by rw [eq,card_erase_of_mem H.hx],
      (H.right x H.hx).mpr rfl⟩
  obtain ⟨S,d,e,q⟩ := a j hj le
  exact ⟨S,d,e,(H.low S d (by omega)).symm.trans q⟩

def attained (U : Menu) (m : Mass) (c : ℤ) : Prop :=
  (∀ S ⊆ U, hits U m S ≤ top U c S.card) ∧
  (∀ i ≤ U.card, ∃ S ⊆ U, S.card=i ∧ hits U m S=top U c i)

def failure (U : Menu) (m : Mass) (c : ℤ) (S : Menu) : Bool :=
  decide (hits U m S ≠ top U c S.card)

theorem realizes.hit {U : Menu} {m : Mass} {f : Coloring} {c : ℤ}
    (h : realizes U m f c) (a : avail U f) : attained U m c := by
  constructor
  · intro S hs
    rw [h.2 S hs,top]
    split_ifs <;> omega
  · intro i le
    by_cases k : 0<i ∧ i<U.card
    · obtain ⟨S,d,e,q⟩ := a i k.1 k.2
      exact ⟨S,d,e,by rw [h.2 S d,e,top];simp [k.1,k.2,q]⟩
    by_cases z : i=0
    · exact ⟨∅,empty_subset _,by simp [z],by rw [h.2 _ (empty_subset _)];simp [top,z]⟩
    have q : i=U.card := by omega
    exact ⟨U,Subset.refl _,q.symm,by rw [h.2 U (Subset.refl _)];simp [top,q]⟩

theorem realizes.word {U : Menu} {m : Mass} {f : Coloring} {c : ℤ}
    (h : realizes U m f c) (w : List Bool) (hw : w.length < U.card) :
    count (failure U m c) U w = count f U w := by
  have aux (V : Menu) (hv : V ⊆ U) (u : List Bool) (hu : u.length<V.card) :
      count (failure U m c) V u = count f V u := by
    induction u generalizing V with
    | nil => rfl
    | cons b u ih =>
      rw [count,count]
      refine sum_congr rfl (fun i hi => ?_)
      have s := Subset.trans (erase_subset i V) hv
      have q := card_erase_of_mem hi
      have k := card_le_card hv
      have e : 0<(V.erase i).card ∧ (V.erase i).card<U.card := by simp at hu;omega
      have p : failure U m c (V.erase i) = f (V.erase i) := by
        rw [failure,h.2 _ s,top]
        cases t : f (V.erase i) <;> simp [e.1,e.2]
      rw [p,ih _ s (by simp at hu;omega)]
  exact aux U (Subset.refl _) w hw

/-- Every menu smaller than U fails to cover every case, since each
missing test has its own strictly positive singleton weight. -/
theorem valid.strict {U : Menu} {m : Mass} (h : valid U m)
    {S : Menu} (s : S ⊂ U) : hits U m S < hits U m U := by
  obtain ⟨x,hx,nx⟩ := (Finset.ssubset_iff_of_subset s.1).mp s
  have a : ({x} : Menu) ∈ (U \ S).powerset := by simp [hx,nx]
  have b : 0 < m {x} := h.2 _ (by simpa using hx) (singleton_nonempty _)
  have e : ∀ i ∈ (U \ S).powerset, 0 ≤ m i := by
    intro i hi
    rcases eq_empty_or_nonempty i with rfl|q
    · exact le_of_eq h.1.symm
    exact (h.2 _ (Subset.trans (mem_powerset.mp hi) sdiff_subset) q).le
  have v := single_le_sum e a
  rw [hits_diff,hits_diff]
  have c : U \ U = (∅ : Menu) := by ext; simp
  rw [c, powerset_empty, sum_singleton, h.1]
  omega

/-- A common ceiling, equality of every named score through n−2, the
two perfect-order counts, and a signed count for every binary history.
This theorem concerns the primary ground set, with no extra labels. -/
theorem pairedCoverage (n : ℕ) (hn : 3≤n) :
    ∃ (U : Menu) (u v : Mass) (c : ℤ),
    U.card=n ∧ valid U u ∧ valid U v ∧ attained U u c ∧ attained U v c ∧
    (∀ S ⊆ U, S.card+2≤n → hits U u S=hits U v S) ∧
    win (failure U u c) U (n-1)=1 ∧ win (failure U v c) U (n-1)=0 ∧
    (∀ w : List Bool, w.length+1=n →
        (count (failure U u c) U w : ℤ) - count (failure U v c) U w = alt w) := by
  obtain ⟨U,x,y,z,f,g,card,_,_,_,H⟩ := build n hn
  obtain ⟨a,ha⟩ := uniformPad U f
  obtain ⟨b,hb⟩ := uniformPad U g
  obtain ⟨u,hu⟩ := ha (max a b) (le_max_left _ _)
  obtain ⟨v,hv⟩ := hb (max a b) (le_max_right _ _)
  refine ⟨U,u,v,max a b,card,hu.1,hv.1,hu.hit H.avail_both.1,hv.hit H.avail_both.2,
    ?_,?_,?_,?_⟩
  · intro S d s
    rw [hu.2 S d,hv.2 S d,H.low S d (by omega)]
  · unfold win
    rw [hu.word _ (by simp;omega),← card]
    exact H.wins.1
  · unfold win
    rw [hv.word _ (by simp;omega),← card]
    exact H.wins.2
  intro w hw
  rw [hu.word w (by omega),hv.word w (by omega)]
  exact H.sign w (by omega)

#print axioms Incomplete.pairedCoverage
#print axioms Incomplete.valid.strict
end Incomplete
