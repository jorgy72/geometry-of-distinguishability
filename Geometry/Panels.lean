import Geometry.ThinPanel

/-! Fixed questions. The special channel recovers a pad from
    a shear of the ordinary coordinates. -/
namespace Twenty
open Finset Prices
open scoped Classical

abbrev first : Chan := point 0
abbrev second : Chan := point 1
theorem diff12 : first ≠ second := by
  intro e
  have h := congrArg (fun j : Chan => j.val 0) e
  simp [first,second,point,Twin.unit] at h

def dualPoint : Lab :=
  ⟨Twin.toggle 1 (Twin.unit 0),fun h => by
    have := congrFun h 0
    simp [Twin.toggle,Twin.unit,nilv] at this⟩
def axisVector (j : Chan) (k : Fin 9) : Lab :=
  if j=first ∧ k=0 then dualPoint else point k

def mix (j : Chan) (u : Twin.Word 9) (k : Fin 9) :=
  if j=first ∧ k=0 then u 0 ^^ u 1 else u k

theorem acts (j : Chan) (u : Twin.Word 9) (k : Fin 9) :
    Twin.pair (axisVector j k).val u = mix j u k := by
  by_cases h : j=first ∧ k=0
  · simp [axisVector,h,dualPoint,Twin.toggles,Twin.reads,mix]
  · unfold axisVector mix
    rw [if_neg h,if_neg h]; exact Twin.reads k u

theorem mix_inj {u v : Twin.Word 9} (j : Chan)
    (h : ∀ i, mix j u i = mix j v i) : u=v := by
  have s : u 1 = v 1 := by simpa [mix] using h 1
  funext i
  by_cases k : j=first ∧ i=0
  · have a := h i
    unfold mix at a
    rw [if_pos k,if_pos k,s,Bool.xor_left_inj] at a
    rw [k.2,a]
  · simpa [mix,k] using h i

def normPad (x : Option Lab) (z : Bool) : Bool := x.isNone ^^ z
def words (j : Chan) (k : Fin 9) := wire j (dense (axisVector j k) false)
variable (d : Design)

theorem word_read (a : Addr) (x : Option Lab) (z : Bool) (j : Chan) (k : Fin 9) :
    table d false (world a x z) (words j k) =
    ((live j false a && mix j (bits x) k) ^^ normPad x z) := by
  cases x
  · have blank : mix j (bits none) k = false := by
      simp [mix,bits,nilv]
    simp [words,dense,raw,mark,blank,normPad]
  · simp [words,dense,raw,side,support,affine,acts,normPad,bits]

theorem solve_pad {a : Addr} {u v : Twin.Word 9} {s t : Bool}
    (h : ∀ (j : Chan) (k : Fin 9),
      ((live j false a && mix j u k) ^^ s) = ((live j false a && mix j v k) ^^ t)) :
    s=t := by
  rcases a with ⟨(_|i),r⟩
  · have x := h second 0
    have y := h second 1
    have z := h first 0
    simp only [live,Bool.not_false,Bool.true_and,mix,Ne.symm diff12,false_and,if_false,
      and_self,if_true] at x y z
    have f : (u 0 ^^ u 1 ^^ s) = (v 0 ^^ v 1 ^^ t) := z
    rw [Bool.xor_assoc,Bool.xor_assoc,y,Bool.xor_left_inj] at f
    exact Bool.xor_right_inj.mp ((congrArg (· ^^ s) f.symm).trans x)
  · by_cases e : i=first
    · simpa [live,e,diff12] using h second 0
    · simpa [live,e] using h first 0

theorem word_id {a : Addr} {x y : Option Lab} {z w : Bool}
    (h : ∀ j k, table d false (world a x z) (words j k) =
              table d false (world a y w) (words j k)) : x=y ∧ z=w := by
  simp only [word_read] at h
  have n := solve_pad h
  obtain ⟨j,hj⟩ := exists_plus a
  have eq : x=y := by
    apply bits_inj
    apply mix_inj j
    intro i
    simpa only [hj,Bool.true_and,n,Bool.xor_left_inj] using h j i
  subst y
  exact ⟨rfl,Bool.xor_right_inj.mp n⟩

theorem common_panel {K : Type} [Fintype K] (b : Bool) (f : Chan → K → Test)
    (id : ∀ u v, address u = address v →
      (∀ j k, table d b u (f j k) = table d b v (f j k)) → u=v) :
    ∃ C, Panel (table d b) C ∧ C.card ≤ 10+63*Fintype.card K := by
  let q : Axis ⊕ (Chan × K) → Test := Sum.elim Sum.inl (fun w => f w.1 w.2)
  have p := by_index (table d b) q
  rw [Fintype.card_sum,axsize,Fintype.card_prod,csize] at p
  apply p
  intro u v eq
  exact id u v (read_inj (fun k => eq (.inl k))) (fun j k => eq (.inr (j,k)))

theorem panel_a : ∃ C, Panel (table d false) C ∧ C.card ≤ 577 := by
  have p := common_panel d false words
  rw [Fintype.card_fin] at p
  apply p
  intro u v ha seen
  have r (j k) :
      table d false (world (address u) (name u) (pad u)) (words j k) =
        table d false (world (address u) (name v) (pad v)) (words j k) := by
    rw [ha]
    convert seen j k using 2
    rw [← ha]; rfl
  obtain ⟨x,z⟩ := word_id d r
  change world (address u) (name u) (pad u) = world (address v) (name v) (pad v)
  rw [ha,x,z]

theorem panel_b : ∃ C, Panel (table d true) C ∧ C.card ≤ 32140 := by
  obtain ⟨p,h,all⟩ := large_palette
  have r := common_panel d true (fun j (k : p.labels) => stripe p j k.val)
  rw [Fintype.card_coe,h] at r
  apply r
  intro u v ha seen
  obtain ⟨j,on⟩ := exists_plus (address v)
  exact stripe_id d p on ha rfl (all _) (all _) (fun k hk => seen j ⟨k,hk⟩)

#print axioms panel_a
#print axioms panel_b
end Twenty
