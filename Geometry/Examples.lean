import Geometry.Lift
import Geometry.Trees
open Finset Prices

/-! Worst-case adaptive depth of the twin catalogues. These matrices allow
    repeated probes. The main paper's simple catalogues use extra markers. -/
namespace Twin
variable {W Q K : Type}

theorem survey (A : W → Q → Bool) (S : Finset W) (p : K → Q)
    (C : Finset K) (d : ℕ)
    (finish : ∀ R : Finset W, R ⊆ S →
      (∀ j ∈ C, ∀ x ∈ R, ∀ y ∈ R, A x (p j) = A y (p j)) →
      Tree A R d) : Tree A S (C.card+d) := by
  classical
  induction C using Finset.induction_on generalizing S with
  | empty =>
    rw [card_empty,zero_add]
    exact finish S (by simp) (by simp)
  | @insert a C ha ih =>
    rw [card_insert_of_not_mem ha,Nat.succ_add]
    apply Tree.step (p a)
    intro b
    apply ih
    intro R sub known
    apply finish R (sub.trans (filter_subset _ _))
    intro j hj x hx y hy
    rcases mem_insert.mp hj with rfl|mem
    · exact (mem_filter.mp (sub hx)).2.trans (mem_filter.mp (sub hy)).2.symm
    · exact known j mem x hx y hy


variable {m s : ℕ}

def steering (j : Fin s) : Probe m s := .inl (.inl j)
def localRead (j : Fin s) (k : Fin m) : Probe m s := .inl (.inr (j,k))
def affineRead (k : Fin m) : Probe m s := .inr (.inl (.inl ((unit k,false),0)))
def pointRead (i : Word m) : Probe m s := .inr (.inr (.inl ((i,false),i)))


theorem zeroParity (x : Word s) (h : ∀ j, x j = false) : parity x = false := by
  simp [parity,pair,h]


theorem read_address (x : Word s) (k : Fin m) :
    ∃ c : Probe m s, ∀ i, test false (i,x) c = i k := by
  by_cases h : parity x = false
  · exact ⟨affineRead k,fun i => by simp [affineRead,test,h,pos,reads]⟩
  obtain ⟨j,hj⟩ : ∃ j, x j = true := by
    by_contra! nc
    apply h
    apply zeroParity
    intro j
    simpa using nc j
  exact ⟨localRead j k,fun i => by simp [localRead,test,fixed,hj]⟩


theorem bits {R : Finset (World m s)}
    (agree : ∀ j ∈ (univ : Finset (Fin s)), ∀ x ∈ R, ∀ y ∈ R,
      test false x (steering j) = test false y (steering j))
    {x y : World m s} (hx : x ∈ R) (hy : y ∈ R) : x.2=y.2 := by
  exact funext (fun j => agree j (mem_univ _) x hx y hy)


theorem easy : Tree (@test m s false) univ (s+m) := by
  classical
  have root := survey (@test m s false) univ steering univ m
  simp only [card_univ,Fintype.card_fin] at root
  apply root
  intro R _ agree
  rcases eq_empty_or_nonempty R with e|⟨w,hw⟩
  · exact .leaf (by simp [e])
  choose p hp using (fun k => read_address w.2 k (m:=m))
  have next := survey (@test m s false) R p univ 0
  simp only [card_univ,Fintype.card_fin,add_zero] at next
  apply next
  intro V inc seen
  apply Tree.leaf
  apply card_le_one.mpr
  intro x hx y hy
  have X := bits agree (inc hx) hw
  have Y := bits agree (inc hy) hw
  refine Prod.ext (funext fun j => ?_) (X.trans Y.symm)
  have h := seen j (mem_univ _) x hx y hy
  have ex : x = (x.1,w.2) := Prod.ext rfl X
  have ey : y = (y.1,w.2) := Prod.ext rfl Y
  exact (hp j x.1).symm.trans ((congrArg (fun v => test false v (p j)) ex.symm).trans
    (h.trans ((congrArg (fun v => test false v (p j)) ey).trans (hp j y.1))))


theorem easy_min {d : ℕ} (T : Tree (@test m s false) univ d) : s+m ≤ d := by
  have he := capacity _ T
  simp only [World,Word,card_univ,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_bool,← pow_add] at he
  rw [add_comm]
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp he


theorem distinct_hard : Distinct (@test m s true) := by
  intro x y neq
  by_contra! same
  have e : x.2=y.2 := funext (fun j => same (steering j))
  apply neq
  refine Prod.ext ?_ e
  by_cases h : parity y.2 = true
  · funext j
    have hh := same (affineRead j)
    simpa [affineRead,test,e,h,pos,reads] using hh
  · have hh := same (pointRead x.1)
    simpa [pointRead,test,neg,e,h,eq_comm] using hh


def slice (i : Word m) : World m s := (i, fun _ => false)

theorem rare (c : Probe m s) : ∃ i : Word m, ∃ a : Bool,
    ∀ j : Word m, j ≠ i → test true (slice j) c = a := by
  let z : Word m := fun _ => false
  have h : parity (fun _ : Fin s => false) = false := zeroParity _ (by simp)
  rcases c with ((j|⟨j,k⟩)|(p|((⟨⟨i,b⟩,u⟩)|v)))
  · exact ⟨z,false,fun _ _ => rfl⟩
  · exact ⟨z,false,fun _ _ => rfl⟩
  · exact ⟨z,false,fun _ _ => by simp [test,slice,h]⟩
  · exact ⟨i,b,fun j hj => by simp [test,slice,h,neg,hj]⟩
  · exact ⟨z,true,fun _ _ => by simp [test,slice,h,neg]⟩


theorem thin {d} {R : Finset (Word m)}
    (T : Tree (fun i c => @test m s true (slice i) c) R d) :
    R.card ≤ d+1 := by
  classical
  induction T with
  | leaf h => omega
  | @step S d c go ih =>
    obtain ⟨i,a,almost⟩ := rare c
    have subset : S.erase i ⊆ part (fun j q => @test m s true (slice j) q) S c a := by
      intro j hj
      obtain ⟨ne,hj⟩ := mem_erase.mp hj
      exact mem_filter.mpr ⟨hj,almost j ne⟩
    have hh := le_trans (card_le_card subset) (ih a)
    by_cases h : i ∈ S
    · rw [card_erase_of_mem h] at hh
      omega
    · rw [erase_eq_of_not_mem h] at hh
      omega


theorem hard {d} (T : Tree (@test m s true) univ d) : 2^m ≤ d+1 := by
  have t := narrow _ T (@slice m s) (fun _ _ he => congrArg Prod.fst he)
    univ (fun i _ => mem_univ _)
  simpa [Word,Fintype.card_fun] using thin t


theorem sizes : Fintype.card (World m s) = 2^(m+s) ∧
    Fintype.card (Probe m s) =
      s+s*m+12*2^m+3*(2^m)^2 := by
  simp [World,Probe,Word,Common,Plus,Minus,Fintype.card_fun,pow_add]
  ring


theorem family (m s : ℕ) :
    law 3 (@test m s false) (@test m s true) ∧
    law s (fun p w => @test m s false w p) (fun p w => @test m s true w p) ∧
    Tree (@test m s false) univ (s+m) ∧
    (∀ d, Tree (@test m s false) univ d → s+m ≤ d) ∧
    Distinct (@test m s true) ∧
    (∀ d, Tree (@test m s true) univ d → 2^m ≤ d+1) :=
  ⟨row3,column_profile,easy,fun _ => easy_min,distinct_hard,fun _ => hard⟩

#print axioms family
#print axioms sizes
end Twin
