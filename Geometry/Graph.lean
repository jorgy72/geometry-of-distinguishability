import Geometry.Edges
/-!
  The exact setting-cost equivalence for graph-encoded binary histories,
  for every positive budget of edited coordinates. The complexity of
  obtaining the words and the matrix bookkeeping are in the paper.
-/
open Real Finset
noncomputable section
namespace Dials.Edge

variable {n k l : ℕ}
abbrev Graph (n : ℕ) := Fin n → Fin n → Prop
abbrev Code (n : ℕ) := Fin n → Fin n → List Bool

def tests (o : Fin k) (w : List Bool) (e : Edit k) : Bool → ℝ :=
  let p := history (3/4) (1/8) w
  readout o e w.length p.1 p.2

def Cover (G : Graph n) (q : ℕ) :=
  ∃ C : Finset (Fin n), C.card ≤ q ∧ ∀ i j, G i j → i ∈ C ∨ j ∈ C

def Can (o : Fin k) (accept : ℝ → (Bool → ℝ) → Prop) (G : Graph n) (W : Code n)
    (q : ℕ) (z : ℝ) :=
  ∃ L : Finset ℝ, L.card ≤ q ∧ ∀ i j, G i j →
    ∃ e : Edit k, Legal e L ∧ accept z (tests o (W i j) e)

theorem no_shortcut (o : Fin k) (h : n ≤ 2^l) {z : ℝ} (hz : |z-tau| ≤ eps l)
    {w : List Bool} {i j : Fin n} (e0 : approx l i j w) {L : Finset ℝ} {e : Edit k}
    (ok : Legal e L) (good : detect z (tests o w e)) :
    e.chosen.card = k ∧ ∃ x ∈ L, Near l i x ∨ Near l j x := by
  unfold tests at good
  rw [e0.1] at good
  exact requires o h hz e0.2.1 e0.2.2 ok good

theorem from_cover (o : Fin k) (h : n ≤ 2^l) {z : ℝ} (hz : |z-tau| ≤ eps l)
    {G : Graph n} {W : Code n} (app : ∀ i j, approx l i j (W i j))
    {q : ℕ} (e0 : Cover G q) : Can o correct G W q z := by
  obtain ⟨C,s,g⟩ := e0
  let L := C.image (fun i => -center l i)
  refine ⟨L,card_image_le.trans s,?_⟩
  intro i j ij
  have a := app i j
  have p : -center l i ∈ L ∨ -center l j ∈ L := by
    rcases g i j ij with u|v
    · exact .inl (mem_image_of_mem _ u)
    · exact .inr (mem_image_of_mem _ v)
  obtain ⟨e,u,_,ok⟩ := sufficient o h hz a.2.1 a.2.2 p
  refine ⟨e,u,?_⟩
  unfold tests
  rw [a.1]
  exact ok

def chosen (l : ℕ) (n : ℕ) (L : Finset ℝ) : Finset (Fin n) := by
  classical
  exact univ.filter (fun i => ∃ x ∈ L, Near l i x)

theorem chosen_iff {i : Fin n} {L : Finset ℝ} :
    i ∈ chosen l n L ↔ ∃ x ∈ L, Near l i x := by
  classical
  simp [chosen]

theorem chosen_size (l n : ℕ) (L : Finset ℝ) :
    (chosen l n L).card ≤ L.card := by
  classical
  let S := chosen l n L
  have pick : ∀ i : {i // i ∈ S}, ∃ x : {x // x ∈ L}, Near l i.val x.val := by
    intro i
    obtain ⟨x,m,p⟩ := chosen_iff.mp i.property
    exact ⟨⟨x,m⟩,p⟩
  choose f hf using pick
  have inj : Function.Injective f := by
    intro a b eq
    have pa := hf a
    rw [eq] at pa
    exact Subtype.ext (decode pa (hf b))
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective _ inj

theorem to_cover (o : Fin k) (h : n ≤ 2^l) {z : ℝ} (hz : |z-tau| ≤ eps l)
    {G : Graph n} {W : Code n} (app : ∀ i j, approx l i j (W i j))
    {q : ℕ} (ok : Can o detect G W q z) : Cover G q := by
  obtain ⟨L,s,p⟩ := ok
  refine ⟨chosen l n L,(chosen_size _ _ _).trans s,?_⟩
  intro i j v
  obtain ⟨e,le,g⟩ := p i j v
  obtain ⟨_,x,m,w⟩ := no_shortcut o h hz (app i j) le g
  exact w.imp (fun u => chosen_iff.mpr ⟨x,m,u⟩) (fun u => chosen_iff.mpr ⟨x,m,u⟩)

theorem weaken (o : Fin k) (G : Graph n) (W : Code n) (q : ℕ) (z : ℝ)
    (ok : Can o correct G W q z) : Can o detect G W q z := by
  obtain ⟨L,b,c⟩ := ok
  refine ⟨L,b,fun i j e => ?_⟩
  obtain ⟨u,t,p⟩ := c i j e
  exact ⟨u,t,Or.inl p⟩

/-- One common assignment of finite words to all ordered pairs,
    independent of the edges, the number of available settings and
    the choice of threshold inside the permitted interval. -/
theorem setting_equivalence (hk : 0 < k) (h : n ≤ 2^l) :
    Fintype.card (Place k) = 6*k+1 ∧ 0 < eps l ∧
    ∃ W : Code n, (∀ i j, (W i j).length = 16*(l+5)) ∧
      ∀ z : ℝ, |z-tau| ≤ eps l →
      (∀ (G : Graph n) (q : ℕ) (o : Fin k),
          (Can o detect G W q z ↔ Cover G q) ∧ (Can o correct G W q z ↔ Cover G q)) ∧
      (∀ (i j : Fin n) (L : Finset ℝ) (o : Fin k) (e : Edit k),
          Legal e L → detect z (tests o (W i j) e) → e.chosen.card=k) := by
  choose W app using represent h
  refine ⟨width hk,eps0 l,W,?_,?_⟩
  · intro i j
    rw [(app i j).1,steps]
    omega
  · intro z hz
    constructor
    · intro G q o
      have up := from_cover (G:=G) (q:=q) o h hz app
      have dn := to_cover (G:=G) (q:=q) o h hz app
      have mid := weaken o G W q z
      exact ⟨⟨dn,fun c => mid (up c)⟩,⟨fun p => dn (mid p),up⟩⟩
    · intro i j L o e v b
      exact (no_shortcut o h hz (app i j) v b).1

#print axioms chosen_size
#print axioms setting_equivalence
end Dials.Edge
