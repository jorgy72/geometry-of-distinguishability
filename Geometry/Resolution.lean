import Geometry.Unique
import Geometry.Examples
namespace Simple
open Twin Prices Finset
variable {m s : ℕ} (D : Codes m)

def address : State m s → Idx m
  | .inl w => w.1
  | .inr y => y

def flags : State m s → Word s
  | .inl w => w.2
  | .inr _ => fun _ => true

def special : State m s → Bool
  | .inl _ => false
  | .inr _ => true

noncomputable def coord (a : Bool) (x : Word s) (i : Fin (m+2)) : Test m s :=
  if a then .inl (.inr (some i)) else
  if h : ∃ j, x j = true then .inl (.inl (.inr (Classical.choose h,i)))
  else .inr (.inl (unit i,false))

theorem read (w : State m s) (i : Fin (m+2)) :
    table D false w (coord (special w) (flags w) i) = address w i := by
  rcases w with ⟨l,x⟩|y
  · by_cases ex : ∃ j, x j = true
    · simp [coord,special,flags,ex,Classical.choose_spec ex,table,common,fixed,address]
    · have no : ∀ j, x j = false := by
        intro j; exact Bool.eq_false_iff.mpr (fun eq => ex ⟨j,eq⟩)
      simp [coord,special,flags,ex,table,response,pre,entry,zeroParity x no,reads,bright,address]
  · rfl

abbrev Header (s : ℕ) := Option (Option (Fin s))
def first : Header s → Menu m s
  | none => none
  | some none => some (.inl (.inr none))
  | some (some i) => some (.inl (.inl (.inl i)))

theorem agree_first {x y : Hidden m s}
    (h : ∀ i : Header s, pad D false x (first i) = pad D false y (first i)) :
    x.2=y.2 ∧ special x.1=special y.1 ∧ flags x.1=flags y.1 := by
  have z : x.2=y.2 := h none
  have eq (p q : Bool) (e : (p ^^ x.2) = (q ^^ y.2)) : p=q := by
    rw [z] at e
    cases b : y.2 <;> simpa [b] using e
  refine ⟨z,eq _ _ ?_,funext fun i => eq _ _ ?_⟩
  · have obs (w : Hidden m s) : pad D false w (first (some none)) = (special w.1 ^^ w.2) := by
      rcases w with ⟨(_|_),b⟩ <;> rfl
    simpa only [obs] using h (some none)
  · have obs (w : Hidden m s) :
        pad D false w (first (some (some i))) = (flags w.1 i ^^ w.2) := by
      rcases w with ⟨(_|_),b⟩ <;> rfl
    simpa only [obs] using h (some (some i))

noncomputable def follow (x : Hidden m s) (j : Fin (m+2)) : Menu m s :=
  some (coord (special x.1) (flags x.1) j)

theorem same_follow {x y : Hidden m s}
    (h : ∀ i : Header s, pad D false x (first i) = pad D false y (first i)) :
    follow x = follow y := by
  obtain ⟨_,e,f⟩ := agree_first D h
  funext j
  simp only [follow,e,f]

theorem recover {x y : Hidden m s}
    (h : ∀ i : Header s, pad D false x (first i) = pad D false y (first i))
    (g : ∀ j, pad D false x (follow x j) = pad D false y (follow y j)) : x=y := by
  obtain ⟨z,a,f⟩ := agree_first D h
  have labels : address x.1 = address y.1 := by
    funext j
    have hj := g j
    simp only [follow,pad,read,z] at hj
    cases b : y.2 <;> simpa [b] using hj
  refine Prod.ext ?_ z
  generalize x.1 = u at *
  generalize y.1 = v at *
  cases u <;> cases v <;> simp [special,address,flags] at a f labels ⊢
  · exact Prod.ext labels f
  · exact labels

theorem depth :
    Tree (@pad m s D false) univ (s+2+(m+2)) := by
  classical
  have root := survey (@pad m s D false) univ first univ (m+2)
  simp only [Header,card_univ,Fintype.card_option,Fintype.card_fin] at root
  apply root
  intro R _ agree
  rcases eq_empty_or_nonempty R with e|⟨w,hw⟩
  · exact .leaf (by simp [e])
  have within (x y) (hx : x ∈ R) (hy : y ∈ R) (i : Header s) :=
    agree i (mem_univ _) x hx y hy
  have next := survey (@pad m s D false) R (follow w) univ 0
  simp only [card_univ,Fintype.card_fin,add_zero] at next
  apply next
  intro V inc seen
  apply Tree.leaf
  apply card_le_one.mpr
  intro x hx y hy
  apply recover D (within x y (inc hx) (inc hy))
  intro j
  rw [same_follow D (within x w (inc hx) hw),same_follow D (within y w (inc hy) hw)]
  exact seen j (mem_univ j) x hx y hy

abbrev Every (m s : ℕ) := Header s ⊕ (Bool × Option (Fin s) × Fin (m+2))
def select : Every m s → Menu m s
  | .inl i => first i
  | .inr (true,_,j) => some (.inl (.inr (some j)))
  | .inr (false,none,j) => some (.inr (.inl (unit j,false)))
  | .inr (false,some k,j) => some (.inl (.inl (.inr (k,j))))

theorem listed (x : Hidden m s) (j : Fin (m+2)) :
    ∃ v : Every m s, select v = follow x j := by
  unfold follow coord
  split
  · exact ⟨.inr (true,none,j),rfl⟩
  · split
    · exact ⟨.inr (false,some _,j),rfl⟩
    · exact ⟨.inr (false,none,j),rfl⟩

theorem panel :
    Function.Injective (fun w : Hidden m s => fun i : Every m s => pad D false w (select i)) := by
  intro x y eq
  have h (i : Header s) : pad D false x (first i) = pad D false y (first i) :=
    congrFun eq (.inl i)
  apply recover D h
  intro j
  rw [← same_follow D h]
  obtain ⟨i,e⟩ := listed x j
  rw [← e]
  exact congrFun eq i

theorem counts :
    Fintype.card (Hidden m s) = 2*(2^s+1)*2^(m+2) ∧
    Fintype.card (Menu m s) =
      1+(s+s*(m+2)+(m+3))+(2*2^(m+2)+7*(12*(2^m)^2+4*2^m)) ∧
    Fintype.card (Every m s) = (s+2)+2*(s+1)*(m+2) := by
  simp only [Hidden,Menu,Test,Plain,Gate,Every,Header,State,Principal,World,Common,
    Dense,Idx,Fintype.card_option,Fintype.card_prod,Fintype.card_sum,number_sparse,
    Mask,Word,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  constructor
  · ring
  constructor <;> ring

theorem depth_lower {d} (T : Tree (@pad m s D false) univ d) : s+2+(m+2) ≤ d := by
  have total := capacity _ T
  rw [card_univ, (counts (m:=m) (s:=s)).1] at total
  by_contra! lo
  have p := Nat.pow_le_pow_right (by decide : 0<2) (show d ≤ s+1+(m+2) by omega)
  rw [pow_add,pow_succ] at p
  have nz : 0 < 2^(m+2) := by positivity
  nlinarith

#print axioms depth
#print axioms depth_lower
#print axioms counts
#print axioms panel
end Simple
