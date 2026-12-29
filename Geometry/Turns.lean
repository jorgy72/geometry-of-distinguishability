import Geometry.Wheel
/-! A single ordinary history interleaves equal-length lane words.
The first complete turn starts at the actual cue. -/
namespace Mirror
noncomputable section
variable {d q m : ℕ} {p h e : ℝ} {w : Tape} {z : Fin d → Pair}

def source (d : ℕ) (p : ℝ) : Tape :=
  fun _ => (theta d/(H d*p),theta d/(H d*p))
def rings (d : ℕ) (p : ℝ) (l : List Bool) :=
  play d (coast (H d) p) (eps d p) l (source d p)

theorem interleave (z : Fin d → Pair)
    (a : ∀ i : Fin d, w i = (coast h p)^[(i:ℕ)] (z i))
    (L : Fin d → List Bool) (t : ∀ i, (L i).length=m) (e : ℝ) :
    ∃ l : List Bool, l.length=d*m ∧ ∀ i : Fin d,
      play d (coast h p) e l w i =
        (coast h p)^[(i:ℕ)] (chain ((base h p)^[d]) e (L i) (z i)) := by
  induction m generalizing L with
  | zero =>
    refine ⟨[],by simp,?_⟩
    intro i
    have h0 := List.length_eq_zero_iff.mp (t i)
    rw [h0,chain,play,a i]
  | succ m ih =>
    let s (i : Fin d) := (L i).headD false
    let M (i : Fin d) := (L i).tail
    have j : ∀ i, (M i).length=m := by
      intro i
      simp [M,List.length_tail,t i]
    have k (i : Fin d) : L i = s i :: M i := by
      unfold s M
      have u := t i
      cases g : L i with
      | nil => simp [g] at u
      | cons x xs => rfl
    obtain ⟨l,b,u⟩ := ih M j
    refine ⟨List.ofFn s ++ l,?_,?_⟩
    · rw [List.length_append,List.length_ofFn,b,Nat.mul_succ,add_comm]
    intro i
    rw [play_append,k i,chain]
    exact play_next (z:=fun i => chain ((base h p)^[d]) e (M i) (z i)) u s i

theorem Tune.start (a : Tune d q p) :
    ∃ (l : List Bool) (z : Fin d → Pair), l.length=d ∧
      (∀ i, within (z i)) ∧
      ∀ i : Fin d, rings d p l i = (coast (H d) p)^[(i:ℕ)] (z i) := by
  let s : Fin d → Bool := fun _ => true
  let z (i : Fin d) := kick (eps d p) (s i)
    ((coast (H d) p)^[d-(i:ℕ)] (source d p i))
  refine ⟨List.ofFn s,z,List.length_ofFn,?_,fun i => play_round s (source d p) i⟩
  intro i
  unfold z coast
  rw [both_it]
  have k := a.cue
  have j := a.atp.it_in (d-(i:ℕ)) (show basin (theta d/(H d*p)) from
    k.trans (by norm_num))
  have h := abs_le.mp (j.trans k)
  have u := a.square.drive
  simp only [kick,both,source,s,sig,if_true,one_mul,within,basin]
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith [u.hi,u.pos,h.1,h.2]

theorem Tune.interleave (a : Tune d q p) (L : Fin d → List Bool)
    (t : ∀ i, (L i).length=m) :
    ∃ (l : List Bool) (z : Fin d → Pair), l.length=d*(m+1) ∧
      (∀ i, within (z i)) ∧ ∀ i : Fin d, rings d p l i =
        (coast (H d) p)^[(i:ℕ)] (chain (turnMap d p) (eps d p) (L i) (z i)) := by
  obtain ⟨w,z,k,y,j⟩ := a.start
  obtain ⟨l,b,u⟩ := Mirror.interleave z j L t (eps d p)
  refine ⟨l++w,z,by rw [List.length_append,b,k,Nat.mul_succ],y,?_⟩
  intro i
  unfold rings
  rw [play_append]
  exact u i

#print axioms Tune.interleave
end
end Mirror
