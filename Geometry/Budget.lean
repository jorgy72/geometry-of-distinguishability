import Geometry.Tags
/-! Numerical success bound for every tree with the stated group structure.
    The two classes of hard rows are counted separately. -/
open Prices Leaves Finset
namespace Budget
abbrev Core (X L : Type) := X × L × Bool
abbrev Move (X L : Type) := (X → Bool) ⊕ ((X → Bool) × Option (X × L))
abbrev Tag := Fin 4 → Bool
def zero : Tag := fun _ => false

section
variable {X L : Type} [DecidableEq X] [DecidableEq L]

def oracle (w : Core X L) : Move X L → Bool
  | .inl f => f w.1
  | .inr (f,e) => (f w.1 ^^ decide (some (w.1,w.2.1) = e)) ^^ w.2.2

theorem admissible : Padded (@oracle X L _ _) Prod.fst (fun w => w.2.2) := by
  intro c
  rcases c with f|⟨f,e⟩
  · exact Or.inl ⟨f,fun _ => rfl⟩
  right
  refine ⟨f,?_⟩
  rintro ⟨g,i,z⟩ ⟨h,j,u⟩ a b
  have x : some (g,i) = e := by
    by_contra no; simp [oracle,no] at a
  have y : some (h,j) = e := by
    by_contra no; simp [oracle,no] at b
  have eq := Option.some.inj (x.trans y.symm)
  have ge : g=h := congrArg Prod.fst eq
  have ij : i=j := congrArg Prod.snd eq
  exact ⟨ge,fun zu => Prod.ext ge (Prod.ext ij zu)⟩

theorem core [Fintype X] [Fintype L] (d : ℕ) :
    Tags.best (@oracle X L _ _) univ d ≤ 2 * G d (Fintype.card X) := by
  obtain ⟨R,_,t,e⟩ := Tags.attained (@oracle X L _ _) univ d
  rw [← e,← card_univ]
  exact padded admissible t univ (fun _ _ => mem_univ _)

end

section
variable {U V P Q : Type} (A : U → P → Bool) (B : V → Q → Bool)

/-- Simulation on a subset suffices for an upper bound on leaf count. -/
theorem pull {S : Finset U} {d : ℕ} (t : Tree A S d)
    (f : V → U) (inj : Function.Injective f) (R : Finset V)
    (inS : ∀ i ∈ R, f i ∈ S)
    (replace : ∀ p, ∃ q, ∀ i ∈ R, A (f i) p = B i q) : Tree B R d := by
  induction t generalizing R with
  | leaf h => exact .leaf ((card_le_card_of_injOn f inS inj.injOn).trans h)
  | step p _ ih =>
    obtain ⟨q,eq⟩ := replace p
    apply Tree.step q
    intro a
    apply ih a
    · intro i hi
      obtain ⟨hr,v⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨inS i hr,(eq i hr).trans v⟩
    intro p'
    obtain ⟨q',eq'⟩ := replace p'
    exact ⟨q',fun i hi => eq' i (mem_filter.mp hi).1⟩

end

abbrev Part (X L : Type) := Core X L × Tag
abbrev Worlds (X L : Type) := Core (Option X) (Option L) × Tag
def includeAt {X Y L : Type} (f : X → Option Y) (x : Part X L) : Worlds Y L :=
  ((f x.1.1,some x.1.2.1,x.1.2.2),x.2)
def only {X : Type} (_ : Unit) : Option X := none

theorem lift_inj {X Y L : Type} {f : X → Option Y} (inj : Function.Injective f) :
    Function.Injective (@includeAt X Y L f) := by
  rintro ⟨⟨a,b,c⟩,d⟩ ⟨⟨g,h,i⟩,j⟩ e
  simp only [includeAt,Prod.mk.injEq,Option.some.injEq] at e
  exact Prod.ext (Prod.ext (inj e.1.1) (Prod.ext e.1.2.1 e.1.2.2)) e.2

variable {X L P : Type} [DecidableEq X] [DecidableEq L]
def Shape (A : Worlds X L → P → Bool) : Prop :=
    (∀ p, ∃ q, ∀ i : Part X L, i.2 ≠ zero →
       A (includeAt some i) p = Tags.play oracle i q) ∧
    (∀ p, ∃ q, ∀ i : Part Unit L, A (includeAt only i) p = Tags.play oracle i q)

section
variable [Fintype X] [Fintype L]

def ordinary (X L : Type) [Fintype X] [Fintype L] : Finset (Part X L) :=
  univ ×ˢ (univ.erase zero)

omit [DecidableEq X] [DecidableEq L] in
theorem ordinary_card :
    (ordinary X L).card = Fintype.card X * (Fintype.card L * 2) * 15 := by
  simp [ordinary,Core,card_erase_of_mem,Tag,Fintype.card_fun]

omit [DecidableEq X] [DecidableEq L] in
theorem ordinary_mem (x : Part X L) (h : x ∈ ordinary X L) : x.2 ≠ zero :=
  (mem_erase.mp (mem_product.mp h).2).1

/-- Each ordinary group has a four-bit tag, with just zero missing. -/
theorem regular {A : Worlds X L → P → Bool} (sh : Shape A)
    {d : ℕ} {S : Finset (Worlds X L)} (T : Tree A S (d+4)) :
    ((ordinary X L).filter fun i => includeAt some i ∈ S).card ≤
      14*(2*G d (Fintype.card X)) + 2*G (d+1) (Fintype.card X) := by
  let Z := (ordinary X L).filter fun i => includeAt some i ∈ S
  have inT : Tree (Tags.play oracle) Z (d+4) := by
    apply pull A _ T (includeAt some) (lift_inj (Option.some_injective X))
    · exact fun _ hi => (mem_filter.mp hi).2
    intro p
    obtain ⟨q,hq⟩ := sh.1 p
    exact ⟨q,fun i hi => hq i (ordinary_mem i (mem_filter.mp hi).1)⟩
  have m := Tags.punctured_four oracle inT univ
    (fun w hw => ⟨mem_univ _,ordinary_mem w (mem_filter.mp hw).1⟩)
  have d0 := @core X L _ _ _ _ d
  have d1 := @core X L _ _ _ _ (d+1)
  change Z.card ≤ _
  omega

omit [Fintype X] in
theorem special {A : Worlds X L → P → Bool} (sh : Shape A)
    {d : ℕ} {S : Finset (Worlds X L)} (T : Tree A S (d+4)) :
    (univ.filter fun i : Part Unit L => includeAt only i ∈ S).card ≤ 16*(2*G d 1) := by
  let Z := univ.filter fun i : Part Unit L => includeAt (Y:=X) only i ∈ S
  have inT : Tree (Tags.play oracle) Z (d+4) := by
    have o : Function.Injective (@only X) := fun _ _ _ => Subsingleton.elim _ _
    apply pull A _ T (includeAt only) (lift_inj o)
    · exact fun _ hi => (mem_filter.mp hi).2
    intro p
    obtain ⟨q,hq⟩ := sh.2 p
    exact ⟨q,fun i _ => hq i⟩
  have m := Tags.full_four oracle inT univ (fun _ _ => mem_univ _)
  have d0 := @core Unit L _ _ _ _ d
  rw [Fintype.card_unit] at d0
  change Z.card ≤ _
  omega

omit [Fintype X] [Fintype L] [DecidableEq X] [DecidableEq L] in
theorem two_counts {W U V : Type} [Fintype W] [DecidableEq W] (S : Finset W)
    (R : Finset U) (T : Finset V)
    (f : U → W) (g : V → W) (fi : Function.Injective f) (gi : Function.Injective g)
    (apart : ∀ u v, f u ≠ g v) :
    S.card + R.card + T.card ≤ Fintype.card W +
       (R.filter fun i => f i ∈ S).card + (T.filter fun i => g i ∈ S).card := by
  let C := R.filter fun i => ¬ f i ∈ S
  let D := T.filter fun i => ¬ g i ∈ S
  have a : Disjoint (C.image f) (D.image g) := by
    apply disjoint_left.mpr
    intro w hf hg
    obtain ⟨u,_,e⟩ := mem_image.mp hf
    obtain ⟨v,_,e'⟩ := mem_image.mp hg
    exact apart u v (e.trans e'.symm)
  have b : Disjoint S (C.image f ∪ D.image g) := by
    apply disjoint_left.mpr
    intro w hw hv
    rcases mem_union.mp hv with h|h
    · obtain ⟨u,m,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp m).2 hw
    obtain ⟨v,m,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp m).2 hw
  have u := card_le_univ (S ∪ (C.image f ∪ D.image g))
  rw [card_union_of_disjoint b,card_union_of_disjoint a,card_image_of_injective C fi,
       card_image_of_injective D gi] at u
  have cr : (R.filter fun i => f i ∈ S).card+C.card=R.card :=
    filter_card_add_filter_neg_card_eq_card _
  have ct : (T.filter fun i => g i ∈ S).card+D.card=T.card :=
    filter_card_add_filter_neg_card_eq_card _
  omega

omit [DecidableEq X] [DecidableEq L] in
theorem size :
    Fintype.card (Worlds X L) = (Fintype.card X+1)*((Fintype.card L+1)*2)*16 := by
  simp [Worlds,Core,Tag,Fintype.card_fun]

theorem upper {A : Worlds X L → P → Bool} (sh : Shape A)
    {d : ℕ} {S : Finset (Worlds X L)} (T : Tree A S (d+4)) :
    S.card ≤ ((Fintype.card X+1)*32+Fintype.card X*Fintype.card L*2)
      + (14*(2*G d (Fintype.card X)) + 2*G (d+1) (Fintype.card X)) + 16*(2*G d 1) := by
  have o : Function.Injective (@only X) := fun _ _ _ => Subsingleton.elim _ _
  have C := two_counts S (ordinary X L) (univ : Finset (Part Unit L))
     (includeAt some) (includeAt only) (lift_inj (Option.some_injective X)) (lift_inj o)
     (fun _ _ e => by cases congrArg (fun u => u.1.1) e)
  have sc : (univ : Finset (Part Unit L)).card=Fintype.card L*2*16 := by
    simp [Part,Core,Tag,Fintype.card_fun]
  rw [ordinary_card,sc,size] at C
  have a := regular sh T
  have b := special sh T
  have k :
      (Fintype.card X+1)*((Fintype.card L+1)*2)*16=
      ((Fintype.card X+1)*32+Fintype.card X*Fintype.card L*2)+
        Fintype.card X*(Fintype.card L*2)*15+Fintype.card L*2*16 := by ring
  rw [k] at C
  omega

end

/-- A strategy is a function of answers only. -/
inductive Strategy (W Q : Type) : ℕ → Type
  | guess {d : ℕ} (w : W) : Strategy W Q d
  | ask {d : ℕ} (q : Q) (cont : Bool → Strategy W Q d) : Strategy W Q (d+1)

variable {W Q : Type} (A : W → Q → Bool)
def output (w : W) : {d : ℕ} → Strategy W Q d → W
  | _, .guess i => i
  | _, .ask q cont => output w (cont (A w q))

theorem successful {S : Finset W} {d} (u : Strategy W Q d)
    (h : ∀ i ∈ S, output A i u = i) : Tree A S d := by
  induction u generalizing S with
  | guess j =>
    apply Tree.leaf
    apply card_le_one.mpr
    exact fun i hi k hk => (show j=i from h i hi).symm.trans (h k hk)
  | ask q cont ih =>
    apply Tree.step q
    intro b
    apply ih b
    intro i hi
    obtain ⟨si,eq⟩ := mem_filter.mp hi
    have z := h i si
    rw [output,eq] at z
    exact z

theorem count_hits [Fintype W] [DecidableEq W] {d : ℕ} (u : Strategy W Q d) :
    Tree A (univ.filter fun i => output A i u = i) d :=
  successful A u (fun _ hi => (mem_filter.mp hi).2)

abbrev Exp := Worlds (Fin 63) (Fin 511)
theorem size_million : Fintype.card Exp = 1048576 := by
  rw [size,Fintype.card_fin,Fintype.card_fin]

theorem rate {B : Exp → Q → Bool} (sh : Shape B)
    (u : Strategy Exp Q 20) : #{i | output B i u = i} ≤ 87924 := by
  have v := upper (d:=16) sh (count_hits B u)
  rw [Fintype.card_fin,Fintype.card_fin] at v
  exact v.trans (by decide)

#print axioms upper
#print axioms successful
#print axioms rate
end Budget
