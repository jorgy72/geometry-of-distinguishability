import Geometry.Pad

namespace Simple
open Twin Prices Finset
variable {m s : ℕ} (D : Codes m)

theorem pair_comm (x y : Word s) : pair x y = pair y x := by
  simp only [pair,and_comm]

theorem parity_unit (i : Fin s) : parity (unit i) = true :=
  reads i (fun _ => true)

theorem p_zero : parity (fun _ : Fin s => false) = false := by simp [parity,pair]


theorem steer (hs : 2 ≤ s) (a : Bool) : ∃ x : Word s, parity x = a := by
  cases a with
  | false => exact ⟨_,p_zero⟩
  | true => exact ⟨_, parity_unit ⟨0,by omega⟩⟩


theorem neighbor (hs : 2 ≤ s) (i : Fin s) : ∃ j : Fin s, j ≠ i := by
  let z : Fin s := ⟨0,by omega⟩
  let o : Fin s := ⟨1,by omega⟩
  by_cases eq : i = z
  · exact ⟨o, by rw [eq]; intro he; have := congrArg Fin.val he; simp [o,z] at this⟩
  · exact ⟨z,Ne.symm eq⟩

theorem not_top (i : Fin (m+2)) : unit i ≠ top m := by
  obtain ⟨j,h⟩ := neighbor (by omega) i
  intro e
  have atj := congrFun e j
  simp [unit,top,Ne.symm h] at atj


theorem steady (hs : 2 ≤ s) (j : Fin s) (a : Bool) :
    ∃ x : Word s, parity x=a ∧ x j = true := by
  cases a with
  | true => exact ⟨unit j,parity_unit j,by simp [unit]⟩
  | false =>
    obtain ⟨k,ne⟩ := neighbor hs j
    have toggleOne (x : Word s) : parity (toggle k x) = !(parity x) := by simp [parity,toggles]
    exact ⟨toggle k (unit j),by simp [toggleOne,parity_unit],by simp [toggle,unit,Ne.symm ne]⟩


theorem common_both (hs : 2 ≤ s) (p : Common (m+2) s) (a : Bool) :
    ∃ w : Principal m s, parity w.2 = a ∧ fixed w p = true := by
  rcases p with j|⟨j,k⟩ <;> obtain ⟨x,hx,ok⟩ := steady hs j a
  · exact ⟨(top m,x),hx,ok⟩
  · exact ⟨(top m,x),hx,by simp [fixed,ok,top]⟩


theorem half_zero (u : Bool) (p : Gate m) :
    ∃ a : Bool, ∀ w : Principal m s, parity w.2 = a →
      response D u p (.inl w) = false := by
  rcases p with ⟨a,b⟩|⟨g,t⟩
  · exact ⟨!u, fun w hw => by simp [response,pre,entry,bright,hw]⟩
  · rcases g with v|(⟨⟨a,b⟩,i⟩|i)
    · exact ⟨!(u ^^ flip t),fun w hw => by simp [response,pre,entry,hw]⟩
    · exact ⟨u ^^ flip t,fun w hw => by simp [response,pre,entry,hw]⟩
    · exact ⟨u ^^ flip t,fun w hw => by simp [response,pre,entry,hw]⟩


theorem spare (i : Idx m) : ∃ j : Idx m, j ≠ i := by
  let z : Fin (m+2) := ⟨0,by omega⟩
  exact ⟨toggle z i,fun e => by
    have h := congrFun e z
    simp [toggle] at h⟩

theorem sparse_hit (hs : 2 ≤ s) (k : Sparse m) (t : Mask) (u : Bool) :
    ∃ w : Principal m s, response D u (.inr (k,t)) (.inl w) = true := by
  let v := u ^^ flip t
  rcases k with a|(⟨⟨i,b⟩,j⟩|i)
  · obtain ⟨x,h⟩ := steer hs v
    exact ⟨(top m,x),by simp [response,pre,entry,hue,allMask,h,v]⟩
  · obtain ⟨x,h⟩ := steer hs (!v)
    cases b with
    | false => exact ⟨(i,x),by simp [response,pre,entry,hue,allMask,h,v]⟩
    | true =>
      obtain ⟨z,hz⟩ := spare i
      exact ⟨(z,x),by simp [response,pre,entry,hue,allMask,h,v,hz]⟩
  · obtain ⟨x,h⟩ := steer hs (!v)
    exact ⟨(top m,x),by simp [response,pre,entry,hue,allMask,h,v]⟩


theorem common_unique {a b : Common (m+2) s}
    (h : ∀ w : Principal m s, fixed w a = fixed w b) : a=b := by
  rcases a with j | ⟨j,k⟩ <;> rcases b with l | ⟨l,t⟩
  · have eq := h (top m,unit j)
    have jl : j=l := by simpa [fixed,unit] using eq
    rw [jl]
  · have eq := h ((fun _ => false),unit j)
    simp [fixed,unit] at eq
  · have eq := h ((fun _ => false),unit l)
    simp [fixed,unit] at eq
  · have eq := h (unit k,unit j)
    simp [fixed,unit] at eq
    rw [eq.1,eq.2]


theorem marker_unique {a b : Option (Fin (m+2))}
    (h : ∀ y : Idx m, @common m s (.inr a) (.inr y) = @common m s (.inr b) (.inr y)) :
    a=b := by
  rcases a with _|i <;> rcases b with _|j
  · rfl
  · have := h (fun _ => false); simp [common] at this
  · have := h (fun _ => false); simp [common] at this
  · have e : i=j := by simpa [common,unit] using h (unit i)
    rw [e]


theorem plain_unique (hs : 2 ≤ s) {p q : Plain m s}
    (h : ∀ w, common p w = common q w) : p=q := by
  rcases p with a|a <;> rcases q with b|b
  · rw [common_unique (a:=a) (b:=b) (fun w => h (.inl w))]
  · obtain ⟨x,_,hit⟩ := common_both hs a true
    have hh := h (.inl x)
    simp [common,hit] at hh
  · obtain ⟨x,_,hit⟩ := common_both hs b true
    have hh := h (.inl x)
    simp [common,hit] at hh
  · rw [marker_unique (s:=s) (a:=a) (b:=b) (fun y => h (.inr y))]


theorem separate (hs : 2 ≤ s) (p : Plain m s) (q : Gate m) (u : Bool)
    (h : ∀ w, common p w = response D u q w) : False := by
  rcases p with a|b
  · obtain ⟨z,hz⟩ := half_zero (s:=s) D u q
    obtain ⟨w,hw,hit⟩ := common_both hs a z
    exact Bool.noConfusion (hit.symm.trans ((h (.inl w)).trans (hz w hw)))
  rcases q with a|⟨k,t⟩
  · obtain ⟨y,hy,ok⟩ : ∃ y, y ≠ top m ∧
          @common m s (.inr b) (.inr y) = true := by
      cases b with
      | none => exact ⟨unit 0,not_top _,rfl⟩
      | some j => exact ⟨unit j,not_top _,by simp [common,unit]⟩
    have := ok.symm.trans (h (.inr y))
    simp [response,pre,bright,hy] at this
  · obtain ⟨w,hw⟩ := sparse_hit D hs k t u
    have hh := h (.inl w)
    simp [common,hw] at hh


theorem dense_unique {a b : Dense m}
    (h : ∀ i : Idx m, (pair a.1 i ^^ a.2) = (pair b.1 i ^^ b.2)) : a=b := by
  have zero (v : Idx m) : pair v (fun _ => false) = false := by simp [pair]
  have z : a.2 = b.2 := by simpa [zero] using h (fun _ => false)
  refine Prod.ext (funext fun j => ?_) z
  have eq := h (unit j)
  rw [pair_comm a.1,pair_comm b.1,reads,reads,z] at eq
  cases e : b.2 <;> simpa [e] using eq


theorem gate_unique (hs : 2 ≤ s) (u : Bool) {p q : Gate m}
    (h : ∀ w : State m s, response D u p w = response D u q w) : p=q := by
  rcases p with a | ⟨k,t⟩ <;> rcases q with b | ⟨l,v⟩
  · obtain ⟨x,hx⟩ := steer hs u
    apply congrArg Sum.inl
    apply dense_unique
    intro i
    rcases a with ⟨a,z⟩
    rcases b with ⟨b,d⟩
    simpa [response,pre,entry,bright,hx] using h (.inl (i,x))
  · obtain ⟨y,hy,hit⟩ := exists_pos D l v
    have := h (.inr y)
    simp [response,pre,bright,hue,hy,hit] at this
  · obtain ⟨y,hy,hit⟩ := exists_pos D k t
    have := h (.inr y)
    simp [response,pre,bright,hue,hy,hit] at this
  · have eq := marked_distinct (k:=k) (t:=l) (u:=t) (w:=v) D
        (fun y => by simpa [response,pre,hue] using h (.inr y))
    rw [eq.1,eq.2]


theorem table_unique (hs : 2 ≤ s) (u : Bool) {p q : Test m s}
    (h : ∀ w, table D u w p = table D u w q) : p=q := by
  rcases p with a|a <;> rcases q with b|b
  · exact congrArg Sum.inl (plain_unique hs h)
  · exact (separate D hs a b u h).elim
  · exact (separate D hs b a u (fun w => (h w).symm)).elim
  · exact congrArg Sum.inr (gate_unique D hs u h)


theorem sentinel (u : Bool) (q : Test m s) : table D u (.inr (top m)) q = true := by
  rcases q with ((v | (_|k)) | (d|⟨k,t⟩)) <;>
    simp [table,common,response,pre,bright,hue,shade,allMask,top]


theorem table_zero (hs : 2 ≤ s) (u : Bool) (q : Test m s) :
    ∃ x : State m s, table D u x q = false := by
  rcases q with (((a|⟨a,b⟩)|_)|q)
  · exact ⟨.inl ((fun _ => false),fun _ => false),rfl⟩
  · exact ⟨.inl ((fun _ => false),fun _ => false),rfl⟩
  · exact ⟨.inl ((fun _ => false),fun _ => false),by simp [table,common]⟩
  · obtain ⟨b,h⟩ := half_zero (s:=s) D u q
    obtain ⟨x,hx⟩ := steer hs b
    exact ⟨.inl (top m,x),h (top m,x) hx⟩


theorem different (hs : 2 ≤ s) (u : Bool) {p q : Menu m s} {b : Bool}
    (h : ∀ x, pad D u x p = (pad D u x q ^^ b)) : p=q ∧ b=false := by
  let w : State m s := .inr (top m)
  rcases p with _|p <;> rcases q with _|q
  · have := h (w,false)
    simp [pad] at this
    exact ⟨rfl,this⟩
  · obtain ⟨x,hx⟩ := table_zero D hs u q
    have a := h (x,false)
    have c := h (w,false)
    simp [pad,hx] at a
    simp [pad,w,sentinel,a] at c
  · obtain ⟨x,hx⟩ := table_zero D hs u p
    have a := h (x,false)
    have c := h (w,false)
    simp [pad,hx] at a
    simp [pad,w,sentinel,a] at c
  · have e : b = false := by simpa [pad,w,sentinel] using h (w,false)
    refine ⟨congrArg some (table_unique D hs u ?_),e⟩
    intro x
    simpa [pad,e] using h (x,false)

#print axioms different
end Simple
