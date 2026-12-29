import Geometry.Resolution
open Twin Prices Finset

namespace Simple
variable {m s : ℕ} (D : Codes m)

def kernelRow (i : Idx m) : Hidden m s := (.inl (slice i),false)


theorem sparse_restriction (p : Menu m s) :
    ∃ i : Idx m, ∃ a : Bool, ∀ j : Idx m, j ≠ i → pad D true (kernelRow j) p = a := by
  have evenFlag : parity (fun _ : Fin s => false) = false := p_zero
  rcases p with _ | (c | g)
  · exact ⟨top m,false,fun _ _ => rfl⟩
  · rcases c with ((x|⟨x,y⟩)|v)
    · exact ⟨top m,false,fun _ _ => rfl⟩
    · exact ⟨top m,false,fun _ _ => rfl⟩
    · exact ⟨top m,false,fun i _ => by simp [pad,kernelRow,table,common]⟩
  rcases g with ⟨a,b⟩|⟨(k|(⟨⟨i,b⟩,j⟩|k)),t⟩
  · exact ⟨top m,false,fun _ _ => by
      simp [pad,kernelRow,slice,table,response,pre,entry,evenFlag]⟩
  · exact ⟨top m,flip t,fun _ _ => by
      simp [pad,kernelRow,slice,table,response,pre,entry,hue,allMask,evenFlag]⟩
  · refine ⟨i,if flip t then false else b,fun z h => ?_⟩
    simp [pad,kernelRow,slice,table,response,pre,entry,hue,allMask,evenFlag,h]
  · exact ⟨top m,!(flip t),fun _ _ => by
      simp [pad,kernelRow,slice,table,response,pre,entry,hue,allMask,evenFlag]⟩


theorem bound {R : Finset (Idx m)} {d : ℕ}
    (T : Tree (fun i p => @pad m s D true (kernelRow i) p) R d) :
    R.card ≤ d+1 := by
  classical
  induction T with
  | leaf h => omega
  | @step S d c go ih =>
    obtain ⟨i,a,almost⟩ := sparse_restriction D c
    have subset : S.erase i ⊆ part (fun j q => @pad m s D true (kernelRow j) q) S c a := by
      intro j hj
      obtain ⟨ne,hj⟩ := mem_erase.mp hj
      exact mem_filter.mpr ⟨hj,almost j ne⟩
    have hh := le_trans (card_le_card subset) (ih a)
    by_cases h : i ∈ S
    · rw [card_erase_of_mem h] at hh
      omega
    · rw [erase_eq_of_not_mem h] at hh
      omega


theorem hard {d : ℕ} (T : Tree (@pad m s D true) univ d) : 2^(m+2) ≤ d+1 := by
  have inj : Function.Injective (@kernelRow m s) := by
    intro i j he
    have h : (Sum.inl (slice i) : State m s) = Sum.inl (slice j) := congrArg Prod.fst he
    exact congrArg Prod.fst (Sum.inl.inj h)
  have t := narrow _ T (@kernelRow m s) inj univ (fun _ _ => mem_univ _)
  simpa [Idx,Word,Fintype.card_fun] using bound D t


theorem distinctE : Distinct (@pad m s D false) := by
  intro x y ne
  by_contra! all
  exact ne (panel D (funext fun i => all (select i)))


theorem transfer_distinct {W Q : Type} [Fintype Q] {A B : W → Q → Bool}
    (same : law 3 A B) (separating : Distinct A) : Distinct B := by
  intro i j ne
  obtain ⟨q,hq⟩ := separating i j ne
  let x (a : Fin 3) := if a=0 then i else j
  let y (a : Fin 3) := A (x a) q
  have positive : 0 < #{c | (fun a => A (x a) c) = y} :=
    card_pos.mpr ⟨q,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  rw [same x y] at positive
  obtain ⟨p,hp⟩ := card_pos.mp positive
  have e := (mem_filter.mp hp).2
  have left : B i p = A i q := congrFun e 0
  have right : B j p = A j q := congrFun e 1
  exact ⟨p, by rw [left,right]; exact hq⟩


/-- The formula does not demand that any column is sampled redundantly.
    Distinctness is even up to a global inversion of an individual column.
    The existence statement ranges over all m ≥ 5 and s ≥ 2. -/
theorem simple_family (m s : ℕ) (hm : 5 ≤ m) (hs : 2 ≤ s) :
    ∃ A B : Hidden m s → Menu m s → Bool,
    law 3 A B ∧ law s (fun p w => A w p) (fun p w => B w p) ∧
    Distinct A ∧ Distinct B ∧
    (∀ T ∈ ({A,B} : Set _),
        (∀ p, 2 * #{w | T w p = true} = Fintype.card (Hidden m s)) ∧
        (∀ p q b, (∀ w, T w p = (T w q ^^ b)) → p=q ∧ b=false)) ∧
    Tree A univ (s+2+(m+2)) ∧
    (∀ d, Tree A univ d → s+2+(m+2) ≤ d) ∧
    (∃ f : Every m s → Menu m s, Function.Injective (fun w => fun i => A w (f i))) ∧
    (∀ d, Tree B univ d → 2^(m+2) ≤ d+1) := by
  obtain ⟨C⟩ := make_codes m hm
  refine ⟨pad C false,pad C true,rows C,columns C,distinctE C,
    transfer_distinct (rows C) (distinctE C),?_,depth C,fun _ => depth_lower C,
    ⟨select,panel C⟩,fun _ => hard C⟩
  intro T ht
  rcases ht with rfl|ht
  · exact ⟨balanced C false,fun _ _ _ => different C hs false⟩
  have eq : T = pad C true := ht
  subst T
  exact ⟨balanced C true,fun _ _ _ => different C hs true⟩

#print axioms simple_family
#print axioms counts
#print axioms Prices.tree_price
end Simple
