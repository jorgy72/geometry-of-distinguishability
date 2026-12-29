import Geometry.Channels

/-! The concrete two experiments of Twenty Questions.
Labels in this file are complemented so that the marker is zero.
We quantify over every admissible assignment of the two banks and codewords.
-/
namespace Twenty
open Finset Twin
abbrev Axis := Fin 6 ⊕ Fin 4
abbrev Bank := Bool × Fin 16
abbrev Mask := Option Bool
abbrev Dense := Lab × Bool
abbrev Cut := Lab × Bool
abbrev Small := Option Cut
abbrev Extra := Fin 64896 ⊕ (Cut × Fin 127)
abbrev Gate := Dense ⊕ (Small ⊕ (Extra × Mask))
abbrev Test := Axis ⊕ Option (Chan × Gate)
abbrev origin : Addr := (none,Budget.zero)
def tick : Axis → Addr
  | .inl i => (some (point i),Budget.zero)
  | .inr i => (none,unit i)
def readBit (y : Addr) : Axis → Bool
  | .inl i => bits y.1 i
  | .inr i => y.2 i
def world (y : Addr) (x : Option Lab) (z : Bool) : W := ((y.1,x,z),y.2)
def address (w : W) : Addr := (w.1.1,w.2)
abbrev name (w : W) : Option Lab := w.1.2.1
abbrev pad (w : W) : Bool := w.1.2.2
abbrev wire (j : Chan) (g : Gate) : Test := .inr (some (j,g))
abbrev direct : Test := .inr none
abbrev dense (a : Lab) (b : Bool) : Gate := .inl (a,b)
abbrev sparse (l : Lab) (b : Bool) : Gate := .inr (.inl (some (l,b)))

theorem gsize : Fintype.card Gate = 586115 := by
  simp only [Gate,Dense,Small,Cut,Extra,Mask,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_bool,Fintype.card_fin,Fintype.card_option,lsize]
theorem axsize : Fintype.card Axis = 10 := by
  simp [Axis]
theorem qsize : Fintype.card Test = 36925256 := by
  rw [Fintype.card_sum,axsize,Fintype.card_option,Fintype.card_prod,csize,gsize]

structure Design where
  slot : Addr → Option Bank
  covers : ∀ a, ∃ y, slot y = some a
  home : slot origin = none
  clear : ∀ i, slot (tick i) = none
  whole : Fin 64896 ↪ NZ 16
  cut : Fin 127 ↪ NZ 16

theorem design_exists : Nonempty Design := by
  obtain ⟨h⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card Bank ≤ Fintype.card Chan by simp [Bank,csize])
  have s := sized 16
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 64896) ≤ Fintype.card (NZ 16) by rw [Fintype.card_fin]; omega)
  obtain ⟨b⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 127) ≤ Fintype.card (NZ 16) by rw [Fintype.card_fin]; omega)
  let k : Addr → Option Bank := fun y =>
    if y.2 = Budget.zero then none else y.1.bind (Function.partialInv h)
  refine ⟨k,?_,by simp [k,origin],?_,a,b⟩
  · intro u
    refine ⟨(some (h u),unit 0),?_⟩
    have e : unit (0 : Fin 4) ≠ Budget.zero := unit_ne _
    simp [k,e,Function.partialInv_left h.injective]
  · rintro (i|i) <;> simp [tick,k]

def underlying : Extra → Small
  | .inl _ => none
  | .inr (c,_) => some c

def signature (d : Design) : Extra → NZ 16
  | .inl r => d.whole r
  | .inr (_,r) => d.cut r

def baseline : Small → Bool
  | none => false
  | some _ => true

def thin (x : Lab) : Small → Bool
  | none => true
  | some (a,c) => decide (x=a) ^^ c

def affine (x : Lab) (u : Dense) : Bool := pair u.1.val x.val ^^ u.2

def support (x : Lab) : Gate → Bool
  | .inl u => affine x u
  | .inr (.inl s) => thin x s
  | .inr (.inr (e,_)) => thin x (underlying e)

def side : Gate → Bool
  | .inl _ => false
  | .inr (.inl s) => baseline s
  | .inr (.inr (e,m)) => baseline (underlying e) ^^ decide (m=none)

def chosen (m : Mask) (b : Bool) := decide (m=none ∨ m=some b)
def flipAt (d : Design) (e : Extra) (m : Mask) (a : Bank) :=
  chosen m a.1 && (signature d e).val a.2

def mark (d : Design) (y : Addr) (g : Gate) : Bool :=
  match g,d.slot y with
  | .inr (.inr (e,m)),some a => !(flipAt d e m a)
  | _,_ => true

theorem clean (d : Design) {y} (h : d.slot y = none) (g : Gate) :
    mark d y g = true := by
  rcases g with u|(_|⟨e,m⟩) <;> simp [mark,h]

/-- false = A, true = B. -/
def raw (d : Design) (b : Bool) (y : Addr) (j : Chan) (g : Gate) : Option Lab → Bool
  | none => mark d y g
  | some x => live j (b ^^ side g) y && support x g

def table (d : Design) (b : Bool) (w : W) : Test → Bool
  | .inl i => readBit (address w) i
  | .inr none => pad w
  | .inr (some (j,g)) => raw d b (address w) j g (name w) ^^ pad w

@[simp] theorem at_addr (d : Design) (b : Bool) (y : Addr) (x : Option Lab) (z : Bool)
    (i : Axis) : table d b (world y x z) (.inl i) = readBit y i := rfl
@[simp] theorem at_pad (d : Design) (b : Bool) (y : Addr) (x : Option Lab) (z : Bool) :
    table d b (world y x z) direct = z := rfl
@[simp] theorem at_gate (d : Design) (b : Bool) (y : Addr) (x : Option Lab) (z : Bool)
    (j : Chan) (g : Gate) : table d b (world y x z) (wire j g) = (raw d b y j g x ^^ z) := rfl

theorem view (w : W) : world (address w) (name w) (pad w) = w := rfl

theorem read_origin (k : Axis) : readBit origin k = false := by
  cases k <;> rfl
theorem read_tick (k j : Axis) : readBit (tick k) j = decide (k=j) := by
  cases k <;> cases j <;> simp [tick,readBit,bits,nilv,point,unit,Budget.zero]
theorem read_inj {a b : Addr} (e : ∀ k, readBit a k = readBit b k) : a=b :=
  Prod.ext (bits_inj (funext fun k => e (.inl k))) (funext fun k => e (.inr k))

theorem negative (g : Gate) (h : side g = true) :
    ∃ s, ∀ x, support x g = thin x s := by
  rcases g with u|(s|⟨e,m⟩)
  · cases h
  · exact ⟨s,fun _ => rfl⟩
  · exact ⟨underlying e,fun _ => rfl⟩

#print axioms design_exists
end Twenty
