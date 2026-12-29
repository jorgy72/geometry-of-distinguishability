import Geometry.TwoRoles
/-! Realizing arbitrary pairs of hit sets at their exact union cost. -/
open Real
noncomputable section
namespace Coedit
variable {n l : ℕ} {i j : Fin n} {s p q d x : ℝ}

theorem Band.identify (h : n ≤ 2^l) (a : Band l i s p q)
    (b : |s| ≤ 1/20) {t : ℝ} (k : Turn t)
    (hit : q+T ≤ Duplex.h*x+t ∧ Duplex.h*x+t ≤ p-T) :
    decode n l x = some i := by
  have f := a.fits b
  have m := (meshLaw l).1
  have m1 := abs_le.mp f.1
  have m2 := abs_le.mp f.2
  obtain ⟨j,v,w⟩ := decode_success (c := single i) (x := x) k h
    (by linarith [hit.1]) (by linarith [hit.2])
  exact (single_has.mp w).symm ▸ v

def knob (l : ℕ) (j : Fin n) (d : ℝ) := (label l j + d*mesh l - T)/Duplex.h
def preset (d : ℝ) := d= -2 ∨ d=0 ∨ d=2
def offset (s : ℝ) := s= -1/20 ∨ s=1/20

theorem preset.range (a : preset d) : -2 ≤ d ∧ d ≤ 2 := by
  rcases a with rfl|rfl|rfl <;> norm_num

theorem knobLaw (h : n ≤ 2^l) (j : Fin n) (a : preset d) :
    |knob l j d| ≤ 1 ∧ Duplex.h*knob l j d+T=label l j+d*mesh l := by
  have b := labelBounds j h
  have c := meshLaw l
  have lo := mul_le_mul_of_nonneg_right a.range.1 c.1.le
  have hi := mul_le_mul_of_nonneg_right a.range.2 c.1.le
  have e : Duplex.h*knob l j d + T = label l j + d*mesh l := by
    rw [knob,mul_div_cancel₀ _ Duplex.hp.ne',sub_add_cancel]
  refine ⟨abs_le.mpr ⟨?_,?_⟩,e⟩ <;> unfold T Duplex.h at e <;>
    linarith [b.1,b.2,c.2.1]

theorem separation {a b : Fin n} (l : ℕ)
    (c : |label l a-label l b| ≤ 5*mesh l) : a=b := by
  have d := abs_le.mp c
  have m := (meshLaw l).1
  unfold label at d
  apply Fin.ext
  rcases lt_trichotomy a.val b.val with v|v|v
  · have h : (a.val:ℝ)+1 ≤ b.val := by exact_mod_cast (show a.val+1 ≤ b.val by omega)
    linarith [mul_le_mul_of_nonneg_right h m.le]
  · exact v
  · have h : (b.val:ℝ)+1 ≤ a.val := by exact_mod_cast (show b.val+1 ≤ a.val by omega)
    linarith [mul_le_mul_of_nonneg_right h m.le]

theorem Band.knobTest (w : Band l i s p q) (h : n ≤ 2^l) (r : offset s)
    (a : preset d) (j : Fin n) :
    (∃ t, Turn t ∧ q+T ≤ Duplex.h*knob l j d+t ∧ Duplex.h*knob l j d+t ≤ p-T)
    ↔ i=j ∧ |d-s| < 2 := by
  have e := (knobLaw h j a).2
  have m := meshLaw l
  have u := abs_le.mp w.1
  have v := abs_le.mp w.2
  unfold Pos at u
  unfold Neg at v
  have aa := mul_le_mul_of_nonneg_right a.range.1 m.1.le
  have ab := mul_le_mul_of_nonneg_right a.range.2 m.1.le
  constructor
  · rintro ⟨t,w0,c,k⟩
    have t0 : t=T := by
      rcases w0 with d0|d0
      · exact d0
      · exfalso
        have b0 := (labelBounds i h).1
        have b1 := (labelBounds j h).2
        unfold T at v c d0 e
        rcases r with rfl|rfl <;> linarith [m.2.1]
    subst t
    have z : i=j := by
      apply separation l
      apply abs_le.mpr
      rcases r with rfl|rfl <;> constructor <;> linarith
    subst j
    refine ⟨rfl,?_⟩
    rcases a with rfl|rfl|rfl <;> rcases r with rfl|rfl <;>
      apply abs_lt.mpr <;> constructor <;> linarith [m.1]
  · rintro ⟨rfl,o⟩
    refine ⟨T,Or.inl rfl,?_⟩
    have y := abs_lt.mp o
    rcases a with rfl|rfl|rfl <;> rcases r with rfl|rfl <;>
      constructor <;> linarith [m.1]

def pick (P Q : Finset (Fin n)) (i : Fin n) : ℝ :=
    if i ∈ P then if i ∈ Q then 0 else -2 else 2

theorem pickLaw (P Q : Finset (Fin n)) (i : Fin n) :
    preset (pick P Q i) ∧
    (i ∈ P ∪ Q → (|pick P Q i- -1/20| < 2 ↔ i ∈ P) ∧
                (|pick P Q i-1/20| < 2 ↔ i ∈ Q)) := by
  by_cases p : i ∈ P <;> by_cases q : i ∈ Q <;>
    norm_num [preset,pick,p,q,abs_lt]

def dial (l : ℕ) (P Q : Finset (Fin n)) : Finset ℝ :=
  (P ∪ Q).image fun j => knob l j (pick P Q j)

theorem Band.testDial (w : Band l i s p q) (h : n ≤ 2^l) (r : offset s)
    (P Q : Finset (Fin n)) :
    Uses (dial l P Q) p q ↔ i ∈ P ∪ Q ∧ |pick P Q i-s| < 2 := by
  constructor
  · rintro ⟨x,hx,_,t,o,v⟩
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    have z := (w.knobTest h r (pickLaw P Q j).1 j).mp ⟨t,o,v⟩
    exact ⟨z.1.symm ▸ hj,z.1.symm ▸ z.2⟩
  · rintro ⟨hx,t⟩
    refine ⟨knob l i (pick P Q i),Finset.mem_image_of_mem _ hx,
      (knobLaw h i (pickLaw P Q i).1).1,?_⟩
    exact (w.knobTest h r (pickLaw P Q i).1 i).mpr ⟨rfl,t⟩

variable {A B : Fin n → Duplex.Point} {W : Fin n → Fin n → List Bool}
def PairMenu (L : Finset ℝ) (A B : Fin n → Duplex.Point) (P Q : Finset (Fin n)) :=
  ∀ i, (live L A i ↔ i ∈ P) ∧ (live L B i ↔ i ∈ Q)

theorem Experiment.knobs (e : Experiment l A B W) (h : n ≤ 2^l) (P Q : Finset (Fin n)) :
    PairMenu (dial l P Q) A B P Q := by
  intro i
  unfold live
  rw [(e.1 i).testDial h (Or.inl rfl),
      (e.2.1 i).testDial h (Or.inr rfl)]
  by_cases c : i ∈ P ∪ Q
  · simp only [c,true_and]
    exact (pickLaw P Q i).2 c
  · have v := mt Finset.mem_union.mpr c
    simp [c,not_or.mp v]

theorem Band.reads {L : Finset ℝ} (h : n ≤ 2^l) (r : Band l i s p q)
    (b : |s| ≤ 1/20) (m : Uses L p q) : i ∈ decodeAll n l L := by
  obtain ⟨x,hx,_,t,k,g⟩ := m
  exact Finset.mem_eraseNone.mpr (Finset.mem_image.mpr ⟨x,hx,r.identify h b k g⟩)

theorem Experiment.union_bound (e : Experiment l A B W) (h : n ≤ 2^l)
    {P Q : Finset (Fin n)} {L : Finset ℝ} (m : PairMenu L A B P Q) :
    (P ∪ Q).card ≤ L.card := by
  apply le_trans _ (card_bound n l L)
  apply Finset.card_le_card
  intro i r
  rcases Finset.mem_union.mp r with w|w
  · exact (e.1 i).reads h leftWin ((m i).1.mpr w)
  · exact (e.2.1 i).reads h rightWin ((m i).2.mpr w)

theorem Experiment.exact (e : Experiment l A B W) (h : n ≤ 2^l)
    (P Q : Finset (Fin n)) (m : ℕ) :
    (∃ L : Finset ℝ, L.card ≤ m ∧ PairMenu L A B P Q) ↔ (P ∪ Q).card ≤ m := by
  constructor
  · rintro ⟨L,u,v⟩
    exact (e.union_bound h v).trans u
  · intro u
    exact ⟨dial l P Q,Finset.card_image_le.trans u,e.knobs h P Q⟩

theorem Experiment.arc (e : Experiment l A B W) (h : n ≤ 2^l)
    (P Q : Finset (Fin n)) (i j : Fin n) :
    FreeHit (W i j) (dial l P Q) ↔ i ∈ P ∨ j ∈ Q := by
  rw [e.score h,(e.knobs h P Q i).1,(e.knobs h P Q j).2]

end Coedit
