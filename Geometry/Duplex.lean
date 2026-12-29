import Geometry.TwoWords
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
/-! A two-unit rational tanh recurrence realizes every vertex-cover objective. -/
open Real Finset
noncomputable section
namespace Duplex
variable {n l : ℕ}
abbrev Graph (n : ℕ) := Fin n → Fin n → Prop
abbrev Code (n : ℕ) := Fin n → Fin n → List Bool

def Covers (G : Graph n) (r : ℕ) :=
  ∃ C : Finset (Fin n), C.card ≤ r ∧ ∀ i j, G i j → i ∈ C ∨ j ∈ C

def Solves (accept : ℝ → (Bool → ℝ) → Prop) (G : Graph n) (W : Code n) (r : ℕ) (z : ℝ) :=
  ∃ L : Finset ℝ, L.card ≤ r ∧ ∀ i j, G i j →
    ∃ e, allowed L e ∧ accept z (test (W i j) e)

def decoded (l n : ℕ) (L : Finset ℝ) : Finset (Fin n) := by
  classical
  exact univ.filter (fun i => ∃ x ∈ L, hit x (label l i) (slack l))

theorem decoded_mem {L : Finset ℝ} {i : Fin n} :
    i ∈ decoded l n L ↔ ∃ x ∈ L, hit x (label l i) (slack l) := by
  classical
  simp [decoded]

theorem decoded_size (L : Finset ℝ) (n l : ℕ) : (decoded l n L).card ≤ L.card := by
  classical
  let S := decoded l n L
  have pick : ∀ i : {i // i ∈ S}, ∃ x : {x // x ∈ L}, hit x.val (label l i.val) (slack l) := by
    intro i
    obtain ⟨x,t,e⟩ := decoded_mem.mp i.property
    exact ⟨⟨x,t⟩,e⟩
  choose f hf using pick
  have t : Function.Injective f := by
    intro a b eq
    have q := hf a
    rw [eq] at q
    exact Subtype.ext (unique_label q (hf b))
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective _ t

theorem lower (t : n ≤ 2^l) {W : Code n} (a : ∀ i j, edge l i j (W i j))
    {z : ℝ} (s : |z-tau| ≤ slack l/10) {G : Graph n} {r : ℕ} (b : Solves detect G W r z) :
    Covers G r := by
  obtain ⟨L,h,p⟩ := b
  refine ⟨decoded l n L,(decoded_size L n l).trans h,?_⟩
  intro i j ij
  obtain ⟨e,u,v⟩ := p i j ij
  obtain ⟨_,x,m,q⟩ := need_one t (a i j) s u v
  exact q.imp (fun a => decoded_mem.mpr ⟨x,m,a⟩) (fun b => decoded_mem.mpr ⟨x,m,b⟩)

theorem upper (t : n ≤ 2^l) {W : Code n} (a : ∀ i j, edge l i j (W i j))
    {z : ℝ} (s : |z-tau| ≤ slack l/10) {G : Graph n} {r : ℕ} (b : Covers G r) :
    Solves correct G W r z := by
  obtain ⟨C,h,p⟩ := b
  let L := C.image (fun i => level (label l i))
  refine ⟨L,card_image_le.trans h,?_⟩
  intro i j e
  apply can_edit t (a i j) s
  rcases p i j e with q|q
  · exact .inl (mem_image_of_mem _ q)
  · exact .inr (mem_image_of_mem _ q)

theorem relax {G : Graph n} {W : Code n} {r : ℕ} {z : ℝ} (a : Solves correct G W r z) :
    Solves detect G W r z := by
  obtain ⟨L,h,p⟩ := a
  refine ⟨L,h,fun i j q => ?_⟩
  obtain ⟨e,b,s⟩ := p i j q
  exact ⟨e,b,.inl s⟩

/-- The same assignment of binary histories works for every graph on
    these vertices, both criteria and the full interval of margins. -/
theorem universal (t : n ≤ 2^l) :
    0 < slack l ∧
    ∃ W : Code n, (∀ i j, (W i j).length = 28*(l+24)) ∧
      ∀ z : ℝ, |z-tau| ≤ slack l/10 →
      (∀ (G : Graph n) (r : ℕ),
        (Solves detect G W r z ↔ Covers G r) ∧ (Solves correct G W r z ↔ Covers G r)) ∧
      (∀ (i j : Fin n) (L : Finset ℝ) (e : Edit),
        allowed L e → detect z (test (W i j) e) → e ≠ none) ∧
      (∀ (i j : Fin n), ∃ x : ℝ, |x| ≤ 1 ∧
        correct z (test (W i j) (some (false,x)))) := by
  choose W a using words t
  refine ⟨(slack0 l).1,W,?_,?_⟩
  · intro i j
    rw [(a i j).1,rounds]
    omega
  · intro z s
    refine ⟨?_,?_,?_⟩
    · intro G r
      exact ⟨⟨lower t a s,fun h => relax (upper t a s h)⟩,
        ⟨fun h => lower t a s (relax h),upper t a s⟩⟩
    · intro i j L e b u
      exact (need_one t (a i j) s b u).1
    · intro i j
      refine ⟨level (label l i),(valid_level (label_bound t i)).1,?_⟩
      rw [score_left]
      exact score_level (label_bound t i) (slack0 l) s (a i j).2.1

#print axioms decoded_size
#print axioms universal
end Duplex
