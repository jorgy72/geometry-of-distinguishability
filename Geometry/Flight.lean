import Geometry.Plot
/-! A uniform two-step return certificate. Signs listed newest first. -/
namespace Mirror
noncomputable section
abbrev Pair := ℝ × ℝ

def enc (A e u v : ℝ) : Pair :=
  (1+e*u-A*e^2*v,1-e*u-A*e^2*v)
def sig (b : Bool) : ℝ := if b then 1 else -1
def step (f : ℝ → ℝ) (e : ℝ) (b : Bool) (q : Pair) : Pair :=
  (f q.1 + sig b*e, f q.2 - sig b*e)
def chain (f : ℝ → ℝ) (e : ℝ) : List Bool → Pair → Pair
  | [], q => q
  | b::l, q => step f e b (chain f e l q)

def Reach (f : ℝ → ℝ) (A e u v : ℝ) :=
  ∃ (l : List Bool) (x y : ℝ), 0 < l.length ∧ box x y ∧
    chain f e l (enc A e x y) = enc A e u v

structure Local (f : ℝ → ℝ) (r A e : ℝ) : Prop where
  rate : Rate r
  pull : ∀ b u v, wide u v → ∃ x y,
     Pull r (sig b) u v x y ∧ step f e b (enc A e x y) = enc A e u v

variable {f : ℝ → ℝ} {r A e u v x y z w : ℝ}

theorem turn (l : List Bool) (p : Pair) :
    chain f e (l.map Bool.not) p.swap = (chain f e l p).swap := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.map_cons,chain,chain,ih]
    cases b <;> simp [step,sig,sub_eq_add_neg]

theorem flip (h : Reach f A e u v) : Reach f A e (-u) v := by
  obtain ⟨l,x,y,p,b,q⟩ := h
  have hswap (i j : ℝ) : enc A e (-i) j = (enc A e i j).swap := by
    ext <;> simp [enc]
    ring
  refine ⟨l.map Bool.not,-x,y,by simpa using p,⟨by rw [abs_neg]; exact b.1,b.2⟩,?_⟩
  rw [hswap,turn,q,hswap]

theorem via {b : Bool} (h : step f e b (enc A e x y) = enc A e u v)
    (p : box x y) : Reach f A e u v :=
  ⟨[b],x,y,by simp,p,h⟩

theorem via2 {b c : Bool} (h : step f e b (enc A e x y) = enc A e u v)
    (j : step f e c (enc A e z w) = enc A e x y) (p : box z w) : Reach f A e u v :=
  ⟨[b,c],z,w,by simp,p, by simpa only [chain,j] using h⟩

theorem box.wider (g : box u v) : wide u v :=
  ⟨by linarith [g.1],abs_le.mpr ⟨by linarith [g.2.1],by linarith [g.2.2]⟩⟩

theorem Local.nonneg (a : Local f r A e) (g : box u v) (l : 0 ≤ u) : Reach f A e u v := by
  have r0 := a.rate
  have h := (abs_le.mp g.1).2
  obtain ⟨x,y,(b : Pull r 1 u v x y),q⟩ := a.pull true u v g.wider
  obtain ⟨i,j,(c : Pull r (-1) u v i j),s⟩ := a.pull false u v g.wider
  obtain ⟨lv,hv⟩ := g.2
  have bx := r0.bottom1 b l h
  have mid := r0.intermediate b lv hv (by linarith)
  rcases le_total v 38 with hv'|lv'
  · rcases le_total 0 x with pos|neg
    · obtain ⟨z,w,d,t⟩ := a.pull true x y mid
      exact via2 q t (r0.bottom b d bx lv hv' (Or.inl ⟨rfl,pos⟩))
    · obtain ⟨z,w,d,t⟩ := a.pull false x y mid
      exact via2 q t (r0.bottom b d bx lv hv' (Or.inr ⟨rfl,neg⟩))
  rcases le_total u (8/10) with p|p
  · exact via s (r0.upper1 c l p lv' hv)
  rcases le_total u (14/10) with m|m
  · have ci : |i| ≤ 3 := r0.bound (by norm_num) (by linarith [c.L]) (by linarith [c.R])
    obtain ⟨z,w,d,t⟩ := a.pull true i j (r0.intermediate c lv hv ci)
    exact via2 s t (r0.upper2 c d p m lv' hv)
  rcases le_total u (19/10) with n|n
  · obtain ⟨z,w,d,t⟩ := a.pull false x y mid
    exact via2 q t (r0.upper3 b d m n lv' hv)
  exact via q (r0.upper4 b n h lv' hv)

theorem Local.back (a : Local f r A e) (g : box u v) : Reach f A e u v := by
  rcases le_total 0 u with l|l
  · exact a.nonneg g l
  · have b : box (-u) v := ⟨by rw [abs_neg]; exact g.1,g.2⟩
    simpa using flip (a.nonneg b (by linarith))

#print axioms Local.back
end
end Mirror
