import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Logic.Equiv.Basic

/-!
The combinatorial construction of Flags. Memory: true marks a loss,
false a good set. Words are read backwards, removing the last purchase first.
No numerical evaluation oracle is part of the proof.
-/

namespace Incomplete
open Finset
abbrev Menu := Finset ℕ
abbrev Coloring := Menu → Bool

def count (f : Coloring) (U : Menu) : List Bool → ℕ
 | [] => 1
 | b :: w => ∑ i ∈ U, if f (U.erase i) = b then count f (U.erase i) w else 0

def alt : List Bool → ℤ
 | [] => 1
 | b :: w => if b then -alt w else alt w

def win (f : Coloring) (U : Menu) (k : ℕ) : ℕ :=
  count f U (List.replicate k false)

theorem countMap (f g : Coloring) (e : ℕ ↪ ℕ) (U : Menu)
    (h : ∀ V ⊂ U, g (V.map e) = f V) (w : List Bool) :
    count g (U.map e) w = count f U w := by
  induction w generalizing U with
  | nil => rfl
  | cons b w ih =>
    rw [count,count,sum_map]
    refine sum_congr rfl (fun i hi => ?_)
    rw [← map_erase, h _ (erase_ssubset hi), ih _ (fun V hv => h V (⟨Subset.trans hv.1 (erase_subset _ _),fun k => (erase_ssubset hi).2 (Subset.trans k hv.1)⟩))]

theorem countEq (f g : Coloring) (U : Menu)
    (h : ∀ V ⊂ U, g V = f V) (w : List Bool) : count g U w = count f U w := by
  simpa using countMap f g (Function.Embedding.refl ℕ) U (by simpa) w

theorem chooseLast (f : Coloring) (U : Menu) (x : ℕ) (hx : x ∈ U) (w : List Bool)
    (last : ∀ i ∈ U, (f (U.erase i) = false ↔ i=x)) :
    count f U (false :: w) = count f (U.erase x) w := by
  rw [count, sum_eq_single_of_mem x hx]
  · simp [(last x hx).mpr rfl]
  intro i hi ne
  simp [last i hi,ne]

structure Pair (U : Menu) (x y : ℕ) (f g : Coloring) : Prop where
  hx : x ∈ U
  hy : y ∈ U
  ne : x ≠ y
  low : ∀ V ⊆ U, V.card+1 < U.card → f V=g V
  left : ∀ i ∈ U, (f (U.erase i)=false ↔ i=y)
  right : ∀ i ∈ U, (g (U.erase i)=false ↔ i=x)
  wins : win f U (U.card-1)=1 ∧ win g U (U.card-1)=0
  sign : ∀ w : List Bool, w.length+1=U.card → (count f U w : ℤ) - count g U w = alt w

theorem mapFixed (U : Menu) (z t : ℕ) (hz : z ∉ U) (ht : t ∉ U) :
    U.map (Equiv.swap z t).toEmbedding = U := by
  ext i
  simp only [mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨a,ha,rfl⟩
    rwa [Equiv.swap_apply_of_ne_of_ne (by rintro rfl; contradiction)
      (by rintro rfl; contradiction)]
  · intro a
    exact ⟨_,a,Equiv.swap_apply_of_ne_of_ne (by rintro rfl; contradiction)
      (by rintro rfl; contradiction)⟩

theorem mapTop (U : Menu) (z t : ℕ) (hz : z ∈ U) (ht : t ∉ U) :
    U.map (Equiv.swap z t).toEmbedding = (insert t U).erase z := by
  have ne : z ≠ t := by rintro rfl; contradiction
  have q := mapFixed (U.erase z) z t (by simp) (fun h => ht (mem_of_mem_erase h))
  rw [map_erase] at q
  simp only [Equiv.toEmbedding_apply, Equiv.swap_apply_left] at q
  have ht' : t ∈ U.map (Equiv.swap z t).toEmbedding :=
    mem_map.mpr ⟨z,hz,by simp⟩
  rw [← insert_erase ht',q,erase_insert_of_ne ne.symm]

def join (f g : Coloring) (U : Menu) (z t : ℕ) (target : Menu) (V : Menu) : Bool :=
  if V.card=U.card then decide (V ≠ target)
  else if t ∉ V then f V
  else if z ∉ V then g (V.map (Equiv.swap z t).toEmbedding)
  else f (V.erase t) || g (V.erase t)


theorem lowerOld {f g : Coloring} {U : Menu} {x y z t : ℕ}
    (H : Pair U x y f g) (hz : z ∈ U) (zx : z ≠ x) (zy : z ≠ y)
    (ht : t ∉ U) (target : Menu) (w : List Bool) :
    count (join f g U z t target) U w = count f U w ∧
    count (join f g U z t target) ((insert t U).erase z) w = count g U w := by
  constructor
  · apply countEq
    intro V h
    have q := card_lt_card h
    have a : t ∉ V := fun k => ht (h.1 k)
    simp [join,ne_of_lt q,a]
  · rw [← mapTop U z t hz ht]
    apply countMap
    intro V h
    have q := card_lt_card h
    have a : t ∉ V := fun k => ht (h.1 k)
    by_cases b : z ∈ V
    · have ht' : t ∈ V.map (Equiv.swap z t).toEmbedding := mem_map.mpr ⟨z,b,by simp⟩
      have hz' : z ∉ V.map (Equiv.swap z t).toEmbedding := by
        intro hc
        obtain ⟨u,hu,ue⟩ := mem_map.mp hc
        have ut : u=t := (Equiv.swap z t).injective (ue.trans (by simp))
        exact a (ut ▸ hu)
      have self : (V.map (Equiv.swap z t).toEmbedding).map (Equiv.swap z t).toEmbedding = V := by
        rw [map_map]
        have e : (Equiv.swap z t).toEmbedding.trans (Equiv.swap z t).toEmbedding =
            Function.Embedding.refl ℕ := by
          ext i
          simp
        rw [e];simp
      simp only [join,card_map,ne_of_lt q,if_false, ht',not_true_eq_false, hz',not_false_eq_true,if_true,self]
    · rw [mapFixed V z t b a]
      simp only [join,ne_of_lt q,if_false,a,not_false_eq_true,if_true]
      by_cases lo : V.card+1<U.card
      · exact H.low V h.1 lo
      have sub : V ⊆ U.erase z := subset_erase.mpr ⟨h.1,b⟩
      have eq : V=U.erase z := eq_of_subset_of_card_le sub (by rw [card_erase_of_mem hz]; omega)
      have ff := (H.left z hz).not.mpr zy
      have gg := (H.right z hz).not.mpr zx
      rw [eq]
      simp_all

theorem bool_true {x : Bool} (h : ¬ x=false) : x=true := by cases x <;> simp_all
theorem pairStep {f g : Coloring} {U : Menu} {x y z t : ℕ}
    (H : Pair U x y f g) (hz : z ∈ U) (zx : z ≠ x) (zy : z ≠ y)
    (ht : t ∉ U) :
    Pair (insert t U) z t (join f g U z t U) (join f g U z t ((insert t U).erase z)) := by
  let V := insert t U
  let F := join f g U z t U
  let G := join f g U z t (V.erase z)
  have card : V.card=U.card+1 := card_insert_of_not_mem ht
  have zs : z ∈ V := mem_insert_of_mem hz
  have ts : t ∈ V := mem_insert_self t U
  have zt : z ≠ t := by rintro rfl; contradiction
  have et : V.erase t=U := erase_insert ht
  have lo : ∀ W ⊆ V, W.card+1<V.card → F W=G W := by
    intro W _ u
    have v : W.card ≠ U.card := by omega
    simp [F,G,join,v]
  have lf : ∀ i ∈ V, (F (V.erase i)=false ↔ i=t) := by
    intro i hi
    have a : (V.erase i).card=U.card := by rw [card_erase_of_mem hi,card];omega
    have e : V.erase i=U ↔ i=t := by
      simpa only [et] using (erase_inj V hi (y:=t))
    simp [F,join,a,e]
  have rt : ∀ i ∈ V, (G (V.erase i)=false ↔ i=z) := by
    intro i hi
    have a : (V.erase i).card=U.card := by rw [card_erase_of_mem hi,card];omega
    simp [G,join,a,erase_inj V hi]
  have cu : 0<U.card := card_pos.mpr ⟨_,hz⟩
  refine ⟨zs,ts,zt,lo,lf,rt,?_,?_⟩
  · change win F V _=1 ∧ win G V _=0
    unfold win
    change count F V (List.replicate (V.card-1) false)=1 ∧ count G V (List.replicate (V.card-1) false)=0
    have pos : V.card-1=U.card-1+1 := by omega
    rw [pos,List.replicate_succ,chooseLast F V t ts _ lf,chooseLast G V z zs _ rt,et]
    rw [(lowerOld H hz zx zy ht U _).1,(lowerOld H hz zx zy ht (V.erase z) _).2]
    exact H.wins
  · intro w hw
    change w.length+1=V.card at hw
    change (count F V w : ℤ) - count G V w = alt w
    cases w with
    | nil => simp at hw;omega
    | cons a w =>
      have hlen : w.length+1=U.card := by simp at hw;omega
      have old := H.sign w hlen
      have split (D : Coloring) :
          count D V (a::w) =
          (∑ i ∈ (V.erase t).erase z, if D (V.erase i)=a then count D (V.erase i) w else 0)
           + (if D (V.erase z)=a then count D (V.erase z) w else 0)
           + (if D (V.erase t)=a then count D (V.erase t) w else 0) := by
        have hz' : z ∈ V.erase t := by rwa [et]
        rw [count,← sum_erase_add _ _ ts,← sum_erase_add _ _ hz']
      have common : (∑ i ∈ (V.erase t).erase z, if F (V.erase i)=a then count F (V.erase i) w else 0)
          = ∑ i ∈ (V.erase t).erase z, if G (V.erase i)=a then count G (V.erase i) w else 0 := by
        refine sum_congr rfl (fun i hi => ?_)
        obtain ⟨iz,it,iV⟩ := (show i≠z ∧ i≠t ∧ i∈V by simpa only [mem_erase] using hi)
        have q : F (V.erase i)=G (V.erase i) := by
          have p := (lf i iV).not.mpr it
          have r := (rt i iV).not.mpr iz
          rw [bool_true p,bool_true r]
        have r : count F (V.erase i) w=count G (V.erase i) w := by
          apply countEq
          intro S sub
          apply lo _ (Subset.trans sub.1 (erase_subset _ _))
          have u := card_lt_card sub
          rw [card_erase_of_mem iV] at u
          omega
        rw [q,r]
      have ft := (lf t ts).mpr rfl
      have gz := (rt z zs).mpr rfl
      have fz := (lf z zs).not.mpr zt
      have gt := (rt t ts).not.mpr zt.symm
      rw [split F,split G,common,ft,gz,bool_true fz,bool_true gt,et]
      have f1 := lowerOld H hz zx zy ht U w
      have g1 := lowerOld H hz zx zy ht (V.erase z) w
      have fu : count F U w = count f U w := f1.1
      have gu : count G U w = count f U w := g1.1
      have fv : count F (V.erase z) w = count g U w := f1.2
      have gv : count G (V.erase z) w = count g U w := g1.2
      rw [fu,gu,fv,gv]
      cases a <;> simp [alt] <;> omega


def initial (a : ℕ) (V : Menu) := decide (V ≠ {1} ∧ V ≠ {a,3})

set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
theorem seed : Pair {1,2,3} 1 2 (initial 1) (initial 2) := by
  refine ⟨by decide,by decide,by decide,?_,?_,?_,?_,?_⟩
  · intro V _ h
    have ca : (2:ℕ)=({1,3} : Menu).card := by decide
    have cb : (2:ℕ)=({2,3} : Menu).card := by decide
    have cc : ({1,2,3} : Menu).card=3 := by decide
    have na : V ≠ {1,3} := fun e => by rw [e] at h;omega
    have nb : V ≠ {2,3} := fun e => by rw [e] at h;omega
    simp [initial,na,nb]
  · intro i h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl <;> decide
  · intro i h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl <;> decide
  · decide
  · intro w h
    have c : ({1,2,3} : Menu).card = 3 := by decide
    rw [c] at h
    rcases w with _|⟨a,_|⟨b,_|⟨d,v⟩⟩⟩ <;> simp only [List.length_nil,List.length_cons] at h
    · omega
    · omega
    · cases a <;> cases b <;> decide
    · omega

/-- There are colorings on every finite size n >= 3 with the signed
enumerator, unique successful order vs none, and exactly two differing facets. -/
theorem build (n : ℕ) (hn : 3≤n) :
    ∃ (U : Menu) (x y z : ℕ) (f g : Coloring),
      U.card=n ∧ z ∈ U ∧ z ≠ x ∧ z ≠ y ∧ Pair U x y f g := by
  induction n,hn using Nat.le_induction with
  | base => exact ⟨{1,2,3},1,2,3,initial 1,initial 2,by decide,by decide,by decide,by decide,seed⟩
  | succ k _ ih =>
    obtain ⟨U,x,y,z,f,g,c,hz,zx,zy,H⟩ := ih
    obtain ⟨t,ht⟩ := exists_nat_subset_range U
    have nt : t∉U := fun a => (Nat.lt_irrefl t) (mem_range.mp (ht a))
    exact ⟨insert t U,z,t,y,_,_,by rw [card_insert_of_not_mem nt,c],
      mem_insert_of_mem H.hy,zy.symm,by rintro rfl;exact nt H.hy,
      pairStep H hz zx zy nt⟩

theorem alt_split (u v : List Bool) :
    alt (u ++ false::v) + alt (u ++ true::v) = 0 := by
  induction u with
  | nil => simp [alt]
  | cons b u ih => cases b <;> simp [alt] <;> omega

/-- Deleting any one place gives exactly equal counts, even with all the
remaining bits specified. Coarser projections follow by summing this equality. -/
theorem Pair.omit {U : Menu} {x y : ℕ} {f g : Coloring} (H : Pair U x y f g)
    (u v : List Bool) (len : u.length+v.length+2=U.card) :
    count f U (u++false::v) + count f U (u++true::v) =
    count g U (u++false::v) + count g U (u++true::v) := by
  have a := H.sign (u++false::v) (by simp;omega)
  have b := H.sign (u++true::v) (by simp;omega)
  have c := alt_split u v
  omega

#print axioms Incomplete.build
#print axioms Incomplete.Pair.omit
end Incomplete
