import Geometry.Magnitude
/-! A quantitative interior theorem. The same finite word works from
every allowed starting pair. -/
namespace Mirror
noncomputable section
variable {f : ℝ → ℝ} {r A e u v x y : ℝ} {p q : Pair}

def within (p : Pair) := basin p.1 ∧ basin p.2
def near (t : ℝ) (p q : Pair) := |p.1-q.1| ≤ t ∧ |p.2-q.2| ≤ t

theorem Bend.calm (b : Bend f r A) (a : basin x) (c : basin y) :
    |f x-f y| ≤ 985/1000 * |x-y| := by
  rcases le_total x y with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    obtain ⟨l,j⟩ := b.rise a c h
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  obtain ⟨l,j⟩ := b.rise c a h
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem Bend.inside (b : Bend f r A) (h : Drive e) (s : Bool) (a : within p) :
    within (step f e s p) := by
  have k {z : ℝ} (v : basin z) : |f z-1| ≤ 985/1000*(1/20) := by
    have t := b.calm v center
    rw [b.fix] at t
    exact t.trans (mul_le_mul_of_nonneg_left v (by norm_num))
  have t : |sig s*e| ≤ 6/10000000 := by
    rw [abs_mul, abs_of_pos h.pos]
    cases s <;> simpa [sig] using h.hi
  have y := abs_le.mp t
  have m := abs_le.mp (k a.1)
  have n := abs_le.mp (k a.2)
  change |f p.1+sig s*e-1| ≤ 1/20 ∧ |f p.2-sig s*e-1| ≤ 1/20
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith

theorem chain_add (l m : List Bool) (q : Pair) :
    chain f e (l++m) q = chain f e l (chain f e m q) := by
  induction l with
  | nil => rfl
  | cons s l ih => rw [List.cons_append,chain,chain,ih]

theorem Bend.stay (b : Bend f r A) (h : Drive e) (l : List Bool) (a : within p) :
    within (chain f e l p) := by
  induction l with
  | nil => exact a
  | cons s l ih => exact b.inside h s ih

theorem Bend.narrow (b : Bend f r A) (h : Drive e) (l : List Bool)
    (a : within p) (c : within q) :
    near ((985/1000)^l.length*(1/10)) (chain f e l p) (chain f e l q) := by
  induction l with
  | nil =>
    rw [List.length_nil,pow_zero,one_mul,chain,chain]
    have k {x y : ℝ} (m : basin x) (n : basin y) : |x-y| ≤ 1/10 := by
      obtain ⟨m1,m2⟩ := abs_le.mp m
      obtain ⟨n1,n2⟩ := abs_le.mp n
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    exact ⟨k a.1 c.1,k a.2 c.2⟩
  | cons s l ih =>
    have x := b.stay h l a
    have y := b.stay h l c
    rw [List.length_cons,pow_succ',mul_assoc]
    simp only [near,chain,step,add_sub_add_right_eq_sub,sub_sub_sub_cancel_right]
    exact ⟨(b.calm x.1 y.1).trans (mul_le_mul_of_nonneg_left ih.1 (by norm_num)),
           (b.calm x.2 y.2).trans (mul_le_mul_of_nonneg_left ih.2 (by norm_num))⟩

theorem Local.long (a : Local f r A e) (m : ℕ) (g : box u v) :
    ∃ (l : List Bool) (x y : ℝ), m ≤ l.length ∧ box x y ∧
      chain f e l (enc A e x y) = enc A e u v := by
  induction m generalizing u v with
  | zero => exact ⟨[],u,v,Nat.zero_le _,g,rfl⟩
  | succ m ih =>
    obtain ⟨l,x,y,h,t,z⟩ := a.back g
    obtain ⟨w,i,j,s,n,q⟩ := ih t
    refine ⟨l++w,i,j,?_,n,by rw [chain_add,q,z]⟩
    rw [List.length_append]
    omega

theorem Bend.net (b : Bend f r A) (h : Drive e) (m : ℕ) (g : box u v) :
    ∃ w : List Bool, w.length=m ∧ ∀ p : Pair, within p →
      near ((985/1000)^m*(1/10)) (chain f e w p) (enc A e u v) := by
  obtain ⟨l,x,y,k,t,z⟩ := (b.criterion h).long m g
  have n : (l.take m).length = m := by simp [k]
  rw [← List.take_append_drop m l,chain_add] at z
  refine ⟨_,n,?_⟩
  intro p a
  have y0 : within (enc A e x y) := b.safe h t
  have v0 := b.narrow h (l.take m) a (b.stay h (l.drop m) y0)
  rwa [z,n] at v0

#print axioms Bend.net
end
end Mirror
