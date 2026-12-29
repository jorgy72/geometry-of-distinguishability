import Geometry.ThreeUnits
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Option
import Mathlib.Tactic.Choose
import Mathlib.Data.Finset.Image
/-! A uniform dyadic alphabet and its finite-menu equivalence. -/
open Real
noncomputable section
namespace Coedit
variable {n l : ℕ}

def divs (l : ℕ) := (2:ℝ)^(l+37)
def code (l : ℕ) (i : Fin n) : ℤ :=
  ⌊divs l * ((label l i - T)/Duplex.h)⌋
def mark (l : ℕ) (i : Fin n) : ℝ := (code l i : ℝ)/divs l

theorem gridLaw (l : ℕ) : Duplex.h ≤ divs l * (mesh l/10) := by
  have e := (meshLaw l).2.2
  unfold divs Duplex.h
  rw [pow_add]
  norm_num
  linarith

theorem rounded (l : ℕ) (i : Fin n) : Names l i (mark l i) := by
  let t := divs l * ((label l i - T)/Duplex.h)
  have p := Int.floor_le t
  have q := Int.lt_floor_add_one t
  have a : 0 < divs l := by unfold divs;positivity
  have u : t*Duplex.h = divs l*(label l i - T) := by
    unfold t
    rw [mul_assoc,div_mul_cancel₀ _ Duplex.hp.ne']
  have v : divs l*mark l i=(⌊t⌋:ℝ) := mul_div_cancel₀ _ a.ne'
  have z := congrArg (fun x => x * Duplex.h) v
  dsimp at z
  have hi := mul_le_mul_of_nonneg_right p Duplex.hp.le
  have lo := mul_le_mul_of_nonneg_right q.le Duplex.hp.le
  have d := gridLaw l
  unfold Names
  apply abs_le.mpr
  constructor <;> apply le_of_mul_le_mul_left _ a <;>
    linarith only [z,u,d,hi,lo,Duplex.hp]

theorem distinct {i j : Fin n} (l : ℕ) (p : mark l i = mark l j) : i=j := by
  have a := abs_le.mp (rounded l i)
  have b := abs_le.mp (rounded l j)
  rw [p] at a
  unfold label at a b
  have s := (meshLaw l).1
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with h|h|h
  · have k : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val by omega)
    linarith [mul_le_mul_of_nonneg_right k s.le]
  · exact h
  · have k : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast (show j.val+1 ≤ i.val by omega)
    linarith [mul_le_mul_of_nonneg_right k s.le]

theorem dyadic {n l : ℕ} (h : n ≤ 2^l) :
    Function.Injective (mark (n:=n) l) ∧ ∀ i : Fin n,
      |mark l i| ≤ 1 ∧ Names l i (mark l i) ∧
        ∃ k : ℤ, mark l i = (k:ℝ)/2^(l+37) := by
  exact ⟨fun _ _ p => distinct l p,fun i =>
    ⟨(rounded l i).small h,rounded l i,code l i,rfl⟩⟩

def decodeAll (n l : ℕ) (L : Finset ℝ) :=
  Finset.eraseNone (L.image (decode n l))

theorem card_bound (n l : ℕ) (L : Finset ℝ) :
    (decodeAll n l L).card ≤ L.card := by
  have f : Function.Injective (some : Fin n → Option (Fin n)) :=
    fun _ _ t => Option.some.inj t
  rw [← Finset.card_image_of_injective (decodeAll n l L) f]
  refine (Finset.card_le_card ?_).trans (Finset.card_image_le (s:=L) (f:=decode n l))
  intro j hj
  obtain ⟨i,mem,rfl⟩ := Finset.mem_image.mp hj
  exact Finset.mem_eraseNone.mp mem

variable {ι : Type}
def Covers (a b : ι → Slot n) (m : ℕ) :=
  ∃ S : Finset (Fin n), S.card ≤ m ∧ ∀ j, ∃ i ∈ S, RowHas (a j) (b j) i

def CorrectMenu (W : ι → List Bool) (z : ℝ) (m : ℕ) :=
  ∃ L : Finset ℝ, L.card ≤ m ∧ ∀ j, ∃ (e : Edit) (t : ℝ),
    e.allowed (L : Set ℝ) ∧ e.cost = 2 ∧ right (W j) e t z

def DetectMenu (W : ι → List Bool) (z : ℝ) (m : ℕ) :=
  ∃ L : Finset ℝ, L.card ≤ m ∧ ∀ j, ∃ (e : Edit) (t : ℝ),
    e.allowed (L : Set ℝ) ∧ e.cost ≤ 2 ∧ Turn t ∧
      Cross z (response (W j) e t true) (response (W j) e t false)

theorem cover_right {a b : ι → Slot n} {W : ι → List Bool} {m : ℕ} {z : ℝ}
    (p : ∀ j, Complete l (a j) (b j) (W j) z)
    (c : Covers a b m) : CorrectMenu W z m := by
  classical
  obtain ⟨S,d,h⟩ := c
  let L := S.image (mark l)
  refine ⟨L,Finset.card_image_le.trans d,fun j => ?_⟩
  obtain ⟨i,mem,g⟩ := h j
  have hj : mark l i ∈ (L : Set ℝ) := Finset.mem_image_of_mem _ mem
  obtain ⟨y,r,u,v⟩ := p j L (mark l i) i hj (rounded l i) g
  exact ⟨press y (mark l i),shift y,r,u,v⟩

theorem right_detect {W : ι → List Bool} {m : ℕ} {z : ℝ}
    (r : CorrectMenu W z m) : DetectMenu W z m := by
  obtain ⟨L,d,g⟩ := r
  refine ⟨L,d,fun j => ?_⟩
  obtain ⟨e,t,p,q,v⟩ := g j
  refine ⟨e,t,p,q.le,?_⟩
  rcases v with ⟨r,k⟩|⟨r,k⟩
  · exact ⟨Or.inl r,Or.inl k⟩
  · exact ⟨Or.inr r,Or.inr k⟩

theorem detect_cover {a b : ι → Slot n} {W : ι → List Bool} {m : ℕ} {z : ℝ}
    (p : ∀ j, Sound l (a j) (b j) (W j) z)
    (c : DetectMenu W z m) : Covers a b m := by
  obtain ⟨L,d,h⟩ := c
  refine ⟨decodeAll n l L,(card_bound n l L).trans d,fun j => ?_⟩
  obtain ⟨e,t,ok,_,tr,w⟩ := h j
  obtain ⟨_,x,mx,_,i,di,r⟩ := p j L e t ok tr w
  exact ⟨i,Finset.mem_eraseNone.mpr (Finset.mem_image.mpr ⟨x,mx,di⟩),r⟩

theorem universal (a b : ι → Slot n) (h : n ≤ 2^l) :
    ∃ W : ι → List Bool, (∀ j, (W j).length=28*(l+54)) ∧
    ∀ z : ℝ, |z-1/10| ≤ 1/(4000000000000000*2^l) →
      (∀ j, Sound l (a j) (b j) (W j) z ∧ Complete l (a j) (b j) (W j) z) ∧
      ∀ m : ℕ, (Covers a b m ↔ CorrectMenu W z m) ∧
        (Covers a b m ↔ DetectMenu W z m) := by
  choose W u v using fun j => threeUnits h (a j) (b j)
  refine ⟨W,u,fun z hz => ⟨fun j => v j z hz,fun m => ?_⟩⟩
  have r : Covers a b m → CorrectMenu W z m :=
    cover_right (l := l) (fun j => (v j z hz).2)
  have d : DetectMenu W z m → Covers a b m :=
    detect_cover (l := l) (fun j => (v j z hz).1)
  exact ⟨⟨r,d ∘ right_detect⟩, ⟨right_detect ∘ r,d⟩⟩

end Coedit
