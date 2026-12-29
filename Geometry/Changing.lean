import Geometry.SumCount

/-!
A changing label is prescribed at each selected total, and zero stays blank.
There is no upper bound on how many different colors can be used.
-/
namespace SumDial
open Finset
variable {f : ℕ → ℕ} {a b c x y z : ℕ}

theorem Forces.pair (s : Forces 2 f a x) (u v : ℕ) (h : u+v=x)
    (e : f u ≠ a) : f v = a :=
  s.residual _ [u] (by simp) (by simp; omega) (by simpa)

private theorem rotation
    (blank : f 0 = 0) (ap : 0 < a) (bp : 0 < b) (cp : 0 < c)
    (xy : x < y) (yz : y < z) (ab : a ≠ b) (bc : b ≠ c)
    (hx : Forces 2 f a x) (hy : Forces 2 f b y) (hz : Forces 2 f c z) :
    x+y < z := by
  by_contra h
  let S := (range (z-x)).filter fun v => f v ≠ b
  have get (v) : v ∈ S ↔ v < z-x ∧ f v ≠ b := by simp [S]
  have init : 0 ∈ S := (get _).mpr ⟨by omega,by omega⟩
  let g : ℕ → ℕ := fun v => if v < y-x then v+(z-y) else v-(y-x)
  have into (v) (hv : v ∈ S) : g v ∈ S.erase 0 := by
    obtain ⟨r,e⟩ := (get v).mp hv
    have k := hy.pair v (y-v) (by omega) e
    have hit : f (g v) = a ∨ f (g v) = c := by
      dsimp [g]
      split
      · exact Or.inr (hz.pair (y-v) _ (by omega) (by omega))
      · exact Or.inl (hx.pair (y-v) _ (by omega) (by omega))
    rw [mem_erase,get]
    exact ⟨by rintro h; rw [h,blank] at hit; omega,by dsimp [g]; split <;> omega,by omega⟩
  have bound : S.card ≤ (S.erase 0).card := by
    apply card_le_card_of_injOn g into
    intro u m v n q
    have := ((get u).mp m).1
    have := ((get v).mp n).1
    dsimp [g] at q
    split at q <;> split at q <;> omega
  exact (not_le.mpr (card_erase_lt_of_mem init)) bound

private def free (f : ℕ → ℕ) (b y : ℕ) :=
  (Icc 1 y).filter fun v => f v ≠ b

private theorem free_bound
    (blank : f 0 = 0) (bp : 0 < b) (hy : Forces 2 f b y) :
    2 * (free f b y).card + 1 ≤ y := by
  let S := free f b y
  let T := (Icc 1 y) \ S
  have inc : S ⊆ Icc 1 y := filter_subset _ _
  have get (i) : i ∈ S ↔ (1 ≤ i ∧ i ≤ y) ∧ f i ≠ b := by simp [S,free]
  let g := fun v => y-v
  have into (v) (hv : v ∈ insert 0 S) : g v ∈ T := by
    have h : v ≤ y ∧ f v ≠ b := by
      rw [mem_insert,get] at hv
      rcases hv with rfl|hx
      · omega
      · omega
    have k := hy.pair v (g v) (by dsimp [g]; omega) h.2
    have hv0 : g v ≠ 0 := by rintro e; rw [e,blank] at k; omega
    rw [show T = _ from rfl,mem_sdiff,get,mem_Icc]
    exact ⟨⟨by omega,by dsimp [g]; omega⟩,by omega⟩
  have cnt : (insert 0 S).card ≤ T.card := by
    apply card_le_card_of_injOn g into
    intro u m v n q
    change u ∈ insert 0 S at m
    change v ∈ insert 0 S at n
    rw [mem_insert,get] at m n
    dsimp [g] at q
    omega
  have zero : 0 ∉ S := by simp [get]
  have eq : T.card = y-S.card := by rw [show T = _ from rfl,card_sdiff inc,Nat.card_Icc]; omega
  rw [card_insert_of_not_mem zero,eq] at cnt
  change 2*S.card+1 ≤ y
  omega

private theorem half_interval (blank : f 0 = 0) (ap : 0 < a)
    (ab : a ≠ b) (hx : Forces 2 f a x) (l r : ℕ) (eq : l+r=x) (yr : r ≤ y) :
    r+1-l ≤ 2*((Icc l r) ∩ free f b y).card := by
  let D := Icc l r
  let T := D ∩ free f b y
  have get (i) : i ∈ T ↔ (l ≤ i ∧ i ≤ r) ∧ (1 ≤ i ∧ i ≤ y) ∧ f i ≠ b := by
    simp [T,D,free]
  have hit (v) (hv : v ∈ D) (ha : f v = a) : v ∈ T := by
    have pos : v ≠ 0 := by rintro e; rw [e,blank] at ha; omega
    rw [get]
    have := mem_Icc.mp hv
    omega
  have into (v) (hv : v ∈ D \ T) : x-v ∈ T := by
    obtain ⟨m,n⟩ := mem_sdiff.mp hv
    have := mem_Icc.mp m
    exact hit _ (mem_Icc.mpr (by omega)) (hx.pair v _ (by omega) fun e => n (hit v m e))
  have cnt : (D \ T).card ≤ T.card := by
    apply card_le_card_of_injOn (fun v => x-v) into
    intro u m v n q
    have := mem_Icc.mp (mem_sdiff.mp m).1
    have := mem_Icc.mp (mem_sdiff.mp n).1
    dsimp at q
    omega
  rw [card_sdiff (show T ⊆ D from inter_subset_left)] at cnt
  have eqD : D.card = r+1-l := Nat.card_Icc _ _
  change r+1-l ≤ 2*T.card
  omega

theorem Forces.pairGap (blank : f 0 = 0) (ap : 0 < a) (bp : 0 < b)
    (xy : x < y) (ab : a ≠ b) (hx : Forces 2 f a x) (hy : Forces 2 f b y) :
    x+2 ≤ y := by
  have p := free_bound blank bp hy
  have q := half_interval blank ap ab hx 0 x (by omega) xy.le
  have w := card_le_card (show Icc 0 x ∩ free f b y ⊆ free f b y from inter_subset_right)
  omega

theorem Forces.tripleStrong
    (blank : f 0 = 0) (ap : 0 < a) (bp : 0 < b) (cp : 0 < c)
    (xy : x < y) (yz : y < z) (ab : a ≠ b) (bc : b ≠ c)
    (hx : Forces 2 f a x) (hy : Forces 2 f b y) (hz : Forces 2 f c z) :
    x+y+3 ≤ z ∧ (∀ m, x = 2*m → x+y+4 ≤ z) := by
  have sep := rotation blank ap bp cp xy yz ab bc hx hy hz
  have p := free_bound blank bp hy
  have q := half_interval blank ap ab hx 0 x (by omega) xy.le
  have w := half_interval blank cp bc.symm hz (z-y) y (by omega) le_rfl
  let S := free f b y
  have dis : Disjoint (Icc 0 x ∩ S) (Icc (z-y) y ∩ S) := by
    rw [disjoint_left]
    intro i m n
    have := mem_Icc.mp (mem_inter.mp m).1
    have := mem_Icc.mp (mem_inter.mp n).1
    omega
  have inc := card_le_card (show (Icc 0 x ∩ S) ∪ (Icc (z-y) y ∩ S) ⊆ S from
    union_subset inter_subset_right inter_subset_right)
  rw [card_union_of_disjoint dis] at inc
  dsimp [S] at inc
  constructor
  · omega
  intro m hm
  omega

theorem Forces.tripleGap
    (blank : f 0 = 0) (ap : 0 < a) (bp : 0 < b) (cp : 0 < c)
    (xy : x < y) (yz : y < z) (ab : a ≠ b) (bc : b ≠ c)
    (hx : Forces 2 f a x) (hy : Forces 2 f b y) (hz : Forces 2 f c z) :
    x+y+3 ≤ z :=
  (Forces.tripleStrong blank ap bp cp xy yz ab bc hx hy hz).1

#print axioms Forces.tripleStrong
end SumDial
