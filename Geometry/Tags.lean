import Geometry.Leaves
/-! Product bounds obtained by asking independent tag bits first. -/
namespace Tags
open Finset Prices Leaves
noncomputable section
variable {W Q I : Type} (A : W → Q → Bool)

theorem best_ex (X : Finset W) (d : ℕ) :
    ∃ R : Finset W, (R ⊆ X ∧ Tree A R d) ∧ ∀ S ⊆ X, Tree A S d → S.card ≤ R.card := by
  classical
  let pool := X.powerset.filter fun T => Tree A T d
  have ok : (∅ : Finset W) ∈ pool :=
    mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), .leaf (by simp)⟩
  obtain ⟨R,hR,ub⟩ := exists_max_image pool card ⟨_,ok⟩
  obtain ⟨sub,tr⟩ := mem_filter.mp hR
  exact ⟨R,⟨mem_powerset.mp sub,tr⟩,fun S hs st => ub S (mem_filter.mpr ⟨mem_powerset.mpr hs,st⟩)⟩

def best (X : Finset W) (d : ℕ) := (best_ex A X d).choose.card

theorem attained (X : Finset W) (d : ℕ) :
    ∃ R ⊆ X, Tree A R d ∧ R.card = best A X d := by
  obtain ⟨h,_⟩ := (best_ex A X d).choose_spec
  exact ⟨_,h.1,h.2,rfl⟩

theorem ub {X S : Finset W} (h : S ⊆ X) {d : ℕ} (t : Tree A S d) :
    S.card ≤ best A X d := (best_ex A X d).choose_spec.2 S h t

theorem positive {X : Finset W} (h : X.Nonempty) (d : ℕ) : 1 ≤ best A X d := by
  classical
  obtain ⟨i,hi⟩ := h
  rw [← card_singleton i]
  exact ub A (singleton_subset_iff.mpr hi) (.leaf (by simp))

theorem mono {S : Finset W} {d : ℕ} (t : Tree A S d) : Tree A S (d+1) := by
  induction t with
  | leaf h => exact .leaf h
  | step q _ ih => exact .step q ih

theorem bmono (X : Finset W) (d : ℕ) : best A X d ≤ best A X (d+1) := by
  obtain ⟨R,h,t,e⟩ := attained A X d
  rw [← e]
  exact ub A h (mono A t)

theorem split (X : Finset W) (d : ℕ) (c : Q) :
    best A (part A X c false) d + best A (part A X c true) d ≤ best A X (d+1) := by
  classical
  obtain ⟨R,r,t,e⟩ := attained A (part A X c false) d
  obtain ⟨S,s,u,f⟩ := attained A (part A X c true) d
  have a : ∀ i ∈ R, A i c = false := fun i h => (mem_filter.mp (r h)).2
  have b : ∀ i ∈ S, A i c = true := fun i h => (mem_filter.mp (s h)).2
  have dis : Disjoint R S := disjoint_left.mpr fun i hi hj => by
    have := a i hi; rw [b i hj] at this; contradiction
  have sub : R ∪ S ⊆ X :=
    union_subset (r.trans (filter_subset _ _)) (s.trans (filter_subset _ _))
  rw [← e,← f,← card_union_of_disjoint dis]
  apply ub A sub
  apply Tree.step c
  intro v
  cases v
  · apply sub_tree t
    intro i hi
    obtain ⟨l,w⟩ := mem_filter.mp hi
    rcases mem_union.mp l with k|k
    · exact k
    rw [b i k] at w; contradiction
  · apply sub_tree u
    intro i hi
    obtain ⟨l,w⟩ := mem_filter.mp hi
    rcases mem_union.mp l with k|k
    · rw [a i k] at w; contradiction
    exact k

/-- k free bits in a binary tag, optionally missing one tag value. -/
def room (k : ℕ) (hole : Bool) : Prop := (if hole then 1 else 0) < k
instance (k : ℕ) (hole : Bool) : Decidable (room k hole) := by unfold room; infer_instance

def bound (X : Finset W) : ℕ → ℕ → Bool → ℕ
  | 0, _, _ => best A X 0
  | d+1,k,hole =>
    if room k hole then bound X d (k-1) hole + bound X d (k-1) false
    else best A X (d+1)

theorem bpos {X : Finset W} (h : X.Nonempty) (d k : ℕ) (e : Bool) :
    1 ≤ bound A X d k e := by
  induction d generalizing k e with
  | zero => exact positive A h 0
  | succ d ih =>
    rw [bound]
    split
    · exact (ih (k-1) e).trans (Nat.le_add_right _ _)
    · exact positive A h _

theorem bound_mono (X : Finset W) (d k : ℕ) (e : Bool) :
    bound A X d k e ≤ bound A X (d+1) k e := by
  induction d generalizing k e with
  | zero =>
    rw [bound,bound]; split
    · simp only [bound]; omega
    · exact bmono A X 0
  | succ d ih =>
    conv_rhs => rw [bound]
    conv_lhs => rw [bound]
    split
    · exact Nat.add_le_add (ih _ _) (ih _ _)
    · exact bmono A X _

theorem bound_split (X : Finset W) (d k : ℕ) (e : Bool) (c : Q) :
    bound A (part A X c false) d k e + bound A (part A X c true) d k e ≤
      bound A X (d+1) k e := by
  induction d generalizing k e with
  | zero =>
    rw [bound,bound,bound]
    split
    · have z (a : Bool) : best A (part A X c a) 0 ≤ best A X 0 := by
        obtain ⟨_,h,t,m⟩ := attained A (part A X c a) 0
        rw [← m]
        exact ub A (h.trans (filter_subset _ _)) t
      exact Nat.add_le_add (z _) (z _)
    · exact split A X 0 c
  | succ d ih =>
    conv_rhs => rw [bound]
    conv_lhs => lhs; rw [bound]
    conv_lhs => rhs; rw [bound]
    split
    · have z := ih (k-1) e
      have a := ih (k-1) false
      omega
    · exact split A X _ c

def play (w : W × (I → Bool)) : Q ⊕ I → Bool
  | .inl q => A w.1 q
  | .inr i => w.2 i

def Fits (X : Finset W) (F : Finset I) (u : I → Bool) (e : Bool)
    (w : W × (I → Bool)) :=
  w.1 ∈ X ∧ (∀ j, j ∉ F → w.2 j = u j) ∧ (e = true → w.2 ≠ u)

/-- For a product class, any set of states separated by an adaptive tree
    is bounded by first resolving the tag, then maximizing per base fiber. -/
theorem front {Z : Finset (W × (I → Bool))} {d : ℕ} (t : Tree (play A) Z d)
    (X : Finset W) (F : Finset I) (u : I → Bool) (e : Bool)
    (sub : ∀ w ∈ Z, Fits X F u e w) : Z.card ≤ bound A X d F.card e := by
  classical
  induction t generalizing X F u e with
  | @leaf S d small =>
    rcases eq_empty_or_nonempty S with p|⟨w,hw⟩
    · simp [p]
    exact small.trans (bpos A ⟨_,(sub w hw).1⟩ _ _ _)
  | @step S d c go ih =>
    have tot := total_parts (play A) S c false
    simp only [Bool.not_false] at tot
    rcases c with q|i
    · have branch (b : Bool) :
          (part (play A) S (.inl q) b).card ≤ bound A (part A X q b) d F.card e := by
        apply ih b _ _ u
        intro w hw
        obtain ⟨h,hq⟩ := mem_filter.mp hw
        obtain ⟨m,j⟩ := sub w h
        exact ⟨mem_filter.mpr ⟨m,hq⟩,j⟩
      rw [← tot]
      exact (Nat.add_le_add (branch _) (branch _)).trans (bound_split A X d F.card e q)
    have fixed (a : Bool) (v : ∀ w ∈ S, w.2 i = a) : S.card ≤ bound A X (d+1) F.card e := by
      have eq : part (play A) S (.inr i) a = S := by
        ext w; simp only [part,mem_filter,play]; exact and_iff_left_of_imp (v w)
      have z := ih a X F u e
      rw [eq] at z
      exact (z sub).trans (bound_mono A X d _ _)
    by_cases hi : i ∈ F
    swap
    · exact fixed (u i) (fun w h => (sub w h).2.1 i hi)
    by_cases ok : room F.card e
    swap
    · unfold room at ok
      have le : F.card ≤ 1 := by split at ok <;> omega
      have ec : e = true := by
        have := card_pos.mpr (show F.Nonempty from ⟨_,hi⟩)
        cases e
        · exact (ok this).elim
        · rfl
      apply fixed (!u i)
      intro w hw
      obtain ⟨_,hs,missing⟩ := sub w hw
      have ne : w.2 i ≠ u i := by
        intro eq
        apply missing ec
        funext j
        by_cases mem : j ∈ F
        · rw [card_le_one.mp le j mem i hi]; exact eq
        exact hs j mem
      cases p : u i <;> cases r : w.2 i <;> simp [p,r] at ne ⊢
    let tag (a : Bool) := fun j => if j=i then a else u j
    have branch (a : Bool) :
        (part (play A) S (.inr i) a).card ≤
        bound A X d (F.card-1) (if a=u i then e else false) := by
      rw [← card_erase_of_mem hi]
      apply ih a _ _ (tag a)
      intro w hw
      obtain ⟨h,hq⟩ := mem_filter.mp hw
      change w.2 i = a at hq
      obtain ⟨m,j,k⟩ := sub w h
      refine ⟨m,?_,?_⟩
      · intro l hl
        by_cases p : l=i
        · simp [tag,p,hq]
        have hnot : l ∉ F := fun hh => hl (mem_erase.mpr ⟨p,hh⟩)
        exact (j l hnot).trans (by simp [tag,p])
      · intro q
        split at q
        · rename_i p
          have z : tag a = u := by
            funext l
            by_cases h : l=i <;> simp [tag,h,p]
          rw [z]; exact k q
        contradiction
    have a := branch false
    have b := branch true
    rw [bound,if_pos ok]
    cases p : u i <;> simp only [p, Bool.false_eq_true, Bool.true_eq_false, if_false, if_true] at a b <;> omega

theorem full_four {Z : Finset (W × (Fin 4 → Bool))} {b : ℕ}
    (t : Tree (play A) Z (b+4)) (X : Finset W) (s : ∀ w ∈ Z, w.1 ∈ X) :
    Z.card ≤ 16 * best A X b := by
  have h := front A t X univ (fun _ => false) false (fun w hw => ⟨s w hw,by simp,by simp⟩)
  have d : bound A X b 0 false = best A X b := by
    cases b <;> simp [bound,room]
  simp only [card_univ,Fintype.card_fin] at h
  simp [bound,room,d] at h
  omega

theorem punctured_four {Z : Finset (W × (Fin 4 → Bool))} {b : ℕ}
    (t : Tree (play A) Z (b+4)) (X : Finset W)
    (s : ∀ w ∈ Z, w.1 ∈ X ∧ w.2 ≠ fun _ => false) :
    Z.card ≤ 14 * best A X b + best A X (b+1) := by
  have h := front A t X univ (fun _ => false) true
    (fun w hw => ⟨(s w hw).1,by simp,fun _ => (s w hw).2⟩)
  have d : bound A X b 0 false = best A X b := by
    cases b <;> simp [bound,room]
  simp only [card_univ,Fintype.card_fin] at h
  simp [bound,room,d] at h
  omega

#print axioms front
#print axioms full_four
#print axioms punctured_four
end
end Tags
