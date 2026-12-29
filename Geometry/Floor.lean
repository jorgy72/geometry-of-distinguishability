import Geometry.Panels
import Geometry.Survival
/-! Forced address wires and independent channelwise panel lower bounds. -/
namespace Twenty
open Finset Prices
open scoped Classical

def sectionOf : Test → Option Chan
  | .inr (some (j,_)) => some j
  | _ => none

def slice (C : Finset Test) (u : Option Chan) := C.filter (fun q => sectionOf q = u)

theorem splitPanel (C : Finset Test) :
    C.card = (slice C none).card + ∑ i : Chan, (slice C (some i)).card := by
  have f := Finset.sum_fiberwise C sectionOf (fun _ => (1:ℕ))
  rw [Fintype.sum_option] at f
  simpa only [sum_const,smul_eq_mul,mul_one,slice] using f.symm

variable (d : Design)

theorem forced {C : Finset Test} {b : Bool} (p : Panel (table d b) C) (i : Axis) :
    Sum.inl i ∈ C := by
  by_contra no
  have e : world origin none false = world (tick i) none false := by
    apply p
    rintro (k|(_|⟨j,g⟩)) h
    · have n : i ≠ k := by intro v; subst k; contradiction
      simp [read_origin,read_tick,n]
    · rfl
    · change table d b _ (wire j g) = table d b _ (wire j g)
      simp [raw,clean d d.home,clean d (d.clear i)]
  have eq : readBit origin i = readBit (tick i) i :=
    congrArg (fun w => readBit (address w) i) e
  simp [read_origin,read_tick] at eq

theorem wires {C : Finset Test} {b : Bool} (p : Panel (table d b) C) :
    10 ≤ (slice C none).card := by
  have s : univ.image (@Sum.inl Axis Padded) ⊆ slice C none := by
    intro t ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    exact mem_filter.mpr ⟨forced d p i,rfl⟩
  have h := card_le_card s
  rw [card_image_of_injective _ Sum.inl_injective,card_univ,axsize] at h
  exact h

theorem outside (b : Bool) (i : Chan) (x y : Lab) (q : Test) (n : sectionOf q ≠ some i) :
    table d b (principalAt i x topTag) q = table d b (principalAt i y topTag) q := by
  rcases q with k|(_|⟨j,g⟩)
  · rfl
  · rfl
  have ne : i ≠ j := fun e => n (congrArg some e.symm)
  have t : topTag ≠ Budget.zero := valid_ne (J:=∅) (Or.inl rfl)
  change table d b _ (wire j g) = table d b _ (wire j g)
  simp only [principalAt,at_gate,raw]
  cases b ^^ side g <;> simp [live,t,ne]

/-- It suffices to ask the selected questions of this one channel. -/
theorem local_panel {C : Finset Test} {b : Bool} (p : Panel (table d b) C) (i : Chan) :
    ∃ S, S.card=511 ∧ region S {i} univ ∅ ∧ Tree (table d b) S (slice C (some i)).card := by
  let f := fun x => principalAt i x topTag
  have e : Function.Injective f := fun _ _ h => (apart h).2.1
  let S := univ.image f
  refine ⟨S,?_,?_,?_⟩
  · exact (card_image_of_injective _ e).trans (card_univ.trans lsize)
  · intro j hj x hx t ht
    have eq : j=i := mem_singleton.mp hj
    have v : t=topTag := by simpa [valid] using ht
    subst j; subst t
    exact mem_image_of_mem f hx
  · apply plan (table d b) S id (slice C (some i))
    intro u hu v hv seen
    obtain ⟨x,_,rfl⟩ := mem_image.mp hu
    obtain ⟨y,_,rfl⟩ := mem_image.mp hv
    apply p
    intro q hq
    by_cases inside : sectionOf q = some i
    · exact seen q (mem_filter.mpr ⟨hq,inside⟩)
    · exact outside d b i x y q inside

theorem accumulate {C : Finset Test} {b : Bool} (p : Panel (table d b) C)
    (k : ℕ) (lb : ∀ i, k ≤ (slice C (some i)).card) : 10+63*k ≤ C.card := by
  have v := Finset.sum_le_sum (s:=univ) (fun i _ => lb i)
  rw [sum_const,card_univ,csize,smul_eq_mul] at v
  rw [splitPanel C]
  exact Nat.add_le_add (wires d p) v

theorem min_panel_a {C : Finset Test} (p : Panel (table d false) C) : 577 ≤ C.card := by
  apply accumulate d p 9
  intro i
  obtain ⟨S,h,_,t⟩ := local_panel d p i
  have v := capacity _ t
  rw [h] at v
  by_contra! n
  exact (by decide : ¬511 ≤ (2:ℕ)^8)
    (v.trans (Nat.pow_le_pow_right (by decide) (by omega)))

theorem min_panel_b {C : Finset Test} (p : Panel (table d true) C) : 32140 ≤ C.card := by
  apply accumulate d p 510
  intro i
  obtain ⟨S,_,r,t⟩ := local_panel d p i
  have w : (univ : Finset Lab).Nonempty := ⟨point 0,mem_univ _⟩
  have v := survive d t r (singleton_nonempty i) w
  simp only [power,card_singleton,one_mul,card_univ,lsize,card_empty,add_zero] at v
  have h := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp v
  omega

#print axioms min_panel_a
#print axioms min_panel_b
end Twenty
