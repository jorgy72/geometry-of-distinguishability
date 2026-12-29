import Geometry.GateName

namespace Twenty
open Finset Twin

theorem on_addr (j : Chan) (s : Bool) : ∃ y, live j s y = true := by
  exact hit _ (show (0:ℤ) < N1 j s by rw [single]; decide)

theorem off_addr (j : Chan) (s : Bool) : ∃ y, live j s y = false := by
  by_contra! e
  have h := single j s
  simp [N1,e,asize] at h

theorem grid_unique {j k : Chan} {s t : Bool} {g h : Gate}
    (eq : ∀ y x, (live j s y && support x g) = (live k t y && support x h)) :
    j=k ∧ (∀ x, support x g = support x h) := by
  obtain ⟨y,hy⟩ := on_addr j s
  obtain ⟨x,hx⟩ := support_hit g
  have f : live k t y = true ∧ support x h = true := by simpa [hy,hx] using (eq y x).symm
  exact ⟨(active_distinct (j:=j) (k:=k) (s:=s) (t:=t) (fun a => by
    simpa [hx,f.2] using eq a x)).1,fun i => by simpa [hy,f.1] using eq y i⟩

theorem wire_unique (d : Design) (b : Bool) {j k : Chan} {g h : Gate}
    (eq : ∀ y x, raw d b y j g x = raw d b y k h x) :
    j=k ∧ g=h := by
  have z := grid_unique (j:=j) (k:=k) (s:=b ^^ side g) (t:=b ^^ side h)
    (g:=g) (h:=h) (fun y x => eq y (some x))
  exact ⟨z.1,identify d z.2 (fun y => eq y none)⟩

theorem nonconstant (d : Design) (b c : Bool) (j : Chan) (g : Gate)
    (e : ∀ y x, raw d b y j g x = c) : False := by
  obtain ⟨y,h⟩ := off_addr j (b ^^ side g)
  have f := e y (some (point 0))
  have t := e origin none
  simp only [raw,h,clean d d.home,Bool.false_and] at f t
  exact Bool.false_ne_true (f.trans t.symm)

theorem base_unique (d : Design) (b : Bool) {p q : Padded} {a : Bool}
    (e : ∀ y x, base d b x p y = (base d b x q y ^^ a)) : p=q ∧ a=false := by
  rcases p with _|⟨j,g⟩ <;> rcases q with _|⟨k,h⟩
  · exact ⟨rfl,by simpa [base] using (e origin none).symm⟩
  · exact (nonconstant d b a k h (fun y x => by
      have f := e y x
      simpa [base,Bool.xor_assoc] using congrArg (· ^^ a) f.symm)).elim
  · exact (nonconstant d b a j g (fun y x => by simpa [base] using e y x)).elim
  have h0 : a=false := by
    have o := e origin none
    cases a <;> simp [base,raw,clean d d.home] at o ⊢
  subst a
  have same := wire_unique d b (j:=j) (k:=k) (g:=g) (h:=h)
    (fun y x => by simpa only [base,Bool.xor_false] using e y x)
  exact ⟨congrArg some (Prod.ext same.1 same.2),rfl⟩

theorem varies (d : Design) (b : Bool) (p : Padded) :
    table d b (world origin none true) (.inr p) ≠
    table d b (world origin none false) (.inr p) := by
  rw [bvalue,bvalue]
  cases base d b none p origin <;> decide

theorem simple (d : Design) (b : Bool) (p q : Test) (a : Bool)
    (e : ∀ w, table d b w p = (table d b w q ^^ a)) : p=q ∧ a=false := by
  rcases p with i|p <;> rcases q with k|q
  · have o : a=false := by simpa [read_origin] using (e (world origin none false)).symm
    subst a
    have f := e (world (tick i) none false)
    simp [read_tick] at f
    exact ⟨congrArg Sum.inl f,rfl⟩
  · have h := (e (world origin none true)).symm.trans (e (world origin none false))
    exact (varies d b q (Bool.xor_left_inj.mp h)).elim
  · have h := (e (world origin none true)).trans (e (world origin none false)).symm
    exact (varies d b p h).elim
  · have h := base_unique d b (p:=p) (q:=q) (a:=a) (fun y x => by
      simpa only [bvalue,Bool.xor_false] using e (world y x false))
    exact ⟨congrArg Sum.inr h.1,h.2⟩

#print axioms simple
end Twenty
