import Geometry.Targets
/-! Exact decoding for arbitrary real shared settings on a single edge. -/
open Real Finset
noncomputable section
namespace Dials.Edge
variable {n k l : ℕ} {e : Edit k} {z a b : ℝ} {L : Finset ℝ} {i j : Fin n}

def Near (l : ℕ) (j : Fin n) (x : ℝ) : Prop := |x+center l j| ≤ rad l/8

theorem side_a (h : e.chosen=sideA k) (o : Fin k) :
    read e (A o) a=e.value (A o) ∧ read e (B o) b=b ∧
    timer k ∉ e.chosen ∧ latch k ∉ e.chosen ∧ A o ∈ e.chosen := by
  simp [read,h,sideA,A,B,timer,latch]

theorem side_b (h : e.chosen=sideB k) (o : Fin k) :
    read e (B o) b=e.value (B o) ∧ read e (A o) a=a ∧
    timer k ∉ e.chosen ∧ latch k ∉ e.chosen ∧ B o ∈ e.chosen := by
  simp [read,h,sideB,A,B,timer,latch]

theorem requires (o : Fin k) (h : n ≤ 2^l) (hz : |z-tau| ≤ eps l)
    (u : close l a i) (v : close l b j) (he : Legal e L)
    (ok : detect z (readout o e (2*steps l) a b)) :
    e.chosen.card = k ∧ ∃ x ∈ L, Near l i x ∨ Near l j x := by
  obtain ⟨z0,z1,t,_,hi⟩ := safety hz
  obtain ⟨i0,im⟩ := close_bounds h u
  obtain ⟨j0,jm⟩ := close_bounds h v
  have q := ((margin_iff o _ _ _ z z0 z1).mp ok).2
  have e1 : tickOut (2*steps l) e ≤ 1 :=
    (abs_lt.mp (tanh_small _)).2.le
  have small : penalty o e a b < 1/8388608 := by
    apply lt_of_le_of_lt q
    unfold scale at t ⊢
    linarith
  have lead (ne : timer k ∉ e.chosen) :
      cost (read e (A o) a + read e (B o) b) ≤ rad l ^ 2 / 8388608 := by
    have eq : tickOut (2*steps l) e = clock (2*steps l+1) := by
      simp [tickOut,clock,read,ne]
    rw [eq] at q
    exact (loss_basic o (fun j => read e (A j) a) (fun j => read e (B j) b)).1.trans (q.trans hi)
  rcases forced he i0 j0 im jm small with d|d
  · obtain ⟨p,r,nt,_,m⟩ := side_a (a:=a) (b:=b) d o
    have l0 := lead nt
    rw [p,r] at l0
    exact ⟨by rw [d,card_a],e.value (A o),(he.2 _ m).1,.inr (value_near v jm (he.2 _ m).2 l0)⟩
  · obtain ⟨p,r,nt,_,m⟩ := side_b (a:=a) (b:=b) d o
    have l0 := lead nt
    rw [p,r,add_comm] at l0
    exact ⟨by rw [d,card_b],e.value (B o),(he.2 _ m).1,.inl (value_near u im (he.2 _ m).2 l0)⟩

theorem finish_edit (o : Fin k) (hz : |z-tau| ≤ eps l)
    (nt : timer k ∉ e.chosen) (nm : latch k ∉ e.chosen)
    (d : penalty o e a b ≤ rad l^2/134217728) :
    correct z (readout o e (2*steps l) a b) := by
  obtain ⟨_,z1,_,h,_⟩ := safety hz
  constructor
  · linarith [negative o (2*steps l) a b nm]
  · have eq : tickOut (2*steps l) e = clock (2*steps l+1) := by
      simp [tickOut,clock,read,nt]
    have q : readout o e (2*steps l) a b true =
        tau + scale * clock (2*steps l+1) - penalty o e a b := by
      simp [readout,read,nm,eq]
    linarith

theorem sufficient (o : Fin k) (h : n ≤ 2^l) (hz : |z-tau| ≤ eps l)
    (u : close l a i) (v : close l b j)
    (w : -center l i ∈ L ∨ -center l j ∈ L) :
    ∃ e : Edit k, Legal e L ∧ e.chosen.card = k ∧ correct z (readout o e (2*steps l) a b) := by
  have val (r : Fin n) : |-center l r| ≤ 1 := by
    rw [abs_neg,abs_le]
    obtain ⟨p,q⟩ := center_bounds h r
    constructor <;> linarith
  rcases w with w|w
  · let y : Edit k := ⟨sideB k,fun _ => -center l i⟩
    refine ⟨y,⟨card_b.le,fun _ _ => ⟨w,val i⟩⟩,card_b,?_⟩
    obtain ⟨_,_,nt,nm,_⟩ := side_b (e:=y) (a:=a) (b:=b) rfl o
    apply finish_edit o hz nt nm
    have p (r : Fin k) : read y (B r) b = -center l i := (side_b (e:=y) (a:=a) (b:=b) rfl r).1
    have q (r : Fin k) : read y (A r) a = a := (side_b (e:=y) (a:=a) (b:=b) rfl r).2.1
    simpa [penalty,loss,p,q] using value_good u
  · let y : Edit k := ⟨sideA k,fun _ => -center l j⟩
    refine ⟨y,⟨card_a.le,fun _ _ => ⟨w,val j⟩⟩,card_a,?_⟩
    obtain ⟨_,_,nt,nm,_⟩ := side_a (e:=y) (a:=a) (b:=b) rfl o
    apply finish_edit o hz nt nm
    have p (r : Fin k) : read y (A r) a = -center l j := (side_a (e:=y) (a:=a) (b:=b) rfl r).1
    have q (r : Fin k) : read y (B r) b = b := (side_a (e:=y) (a:=a) (b:=b) rfl r).2.1
    simpa [penalty,loss,p,q,add_comm] using value_good v

#print axioms requires
#print axioms sufficient
end Dials.Edge
