import Geometry.ColumnLaw
/-! The support plus the marker vector uniquely identifies a gate. -/
namespace Twenty
open Finset Twin

theorem nzBit {m : ℕ} (x : NZ m) : ∃ j, x.val j = true := by
  by_contra! bad
  exact x.property (funext (fun j => by simpa [nilv] using bad j))

theorem hit {X : Type} [Fintype X] (f : X → Bool) (pos : 0 < ∑ i, yes (f i)) :
    ∃ i, f i = true := by
  by_contra! e
  simp [e] at pos

theorem affine_size (u : Dense) : ∑ x, yes (affine x u) = if u.2 then 255 else 256 := by
  rcases u with ⟨a,c⟩
  have h := pair_half a.val a.property
  rw [splitNZ,nil_pair,yzero,show count 9 = 512 from by simp [count,Word,Fintype.card_fun]] at h
  change 2 * ((0:ℤ) + ∑ x : Lab, yes (pair x.val a.val)) = 512 at h
  cases c <;> simp only [affine,pair_symm a.val _,Bool.xor_true,Bool.xor_false,
    yoff,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,lsize,if_true,Bool.false_eq_true,
    if_false,mul_one,Nat.cast_ofNat] <;> linarith

theorem thin_size (s : Small) :
    (∑ x, yes (thin x s)) = match s with
      | none => 511
      | some (_,c) => if c then 510 else 1 := by
  rcases s with _|⟨a,(_|_)⟩ <;> simp [thin,yoff,ydec,sum_sub_distrib,lsize]

theorem dense_ident {u v : Dense} (h : ∀ x, affine x u = affine x v) : u=v := by
  have a := affine_size u
  simp only [h] at a
  rw [affine_size] at a
  have b : u.2 = v.2 := by
    cases h1 : u.2 <;> cases h2 : v.2 <;> simp [h1,h2] at a ⊢
  refine Prod.ext (Subtype.ext ?_) b
  funext j
  have e := h (point j)
  simp only [affine,point,pair_symm _ (unit j),reads,b,Bool.xor_left_inj] at e
  exact e

theorem thin_ident {u v : Small} (h : ∀ x, thin x u = thin x v) : u=v := by
  have a := thin_size u
  simp only [h] at a
  rw [thin_size] at a
  rcases u with _|⟨i,(_|_)⟩ <;> rcases v with _|⟨j,(_|_)⟩ <;> simp at a ⊢
  all_goals simpa [thin] using h i

theorem incompatible {u : Dense} {v : Small} (h : ∀ x, affine x u = thin x v) : False := by
  have a := affine_size u
  simp only [h] at a
  rw [thin_size] at a
  rcases v with _|⟨i,(_|_)⟩ <;> cases h1 : u.2 <;> simp [h1] at a

theorem support_hit (g : Gate) : ∃ x, support x g = true := by
  apply hit
  have p (s : Small) : 0 < ∑ x, yes (thin x s) := by
    rw [thin_size]; rcases s with _|⟨i,(_|_)⟩ <;> norm_num
  rcases g with u|(s|⟨e,m⟩)
  · simp only [support,affine_size]; split <;> decide
  · exact p s
  · exact p (underlying e)

theorem code_unique (d : Design) {e f : Extra} (h : underlying e = underlying f)
    (eq : signature d e = signature d f) : e=f := by
  rcases e with a|⟨c,a⟩ <;> rcases f with b|⟨k,b⟩ <;> simp [underlying] at h ⊢
  · exact d.whole.injective eq
  · exact ⟨h,d.cut.injective eq⟩

theorem one_chosen (m : Mask) : ∃ b, chosen m b = true := by
  rcases m with _|b
  · exact ⟨false,rfl⟩
  · exact ⟨b,by simp [chosen]⟩

theorem code_seen (d : Design) (e : Extra) (m : Mask) :
    ∃ y, mark d y (.inr (.inr (e,m))) = false := by
  obtain ⟨b,h⟩ := one_chosen m
  obtain ⟨i,s⟩ := nzBit (signature d e)
  obtain ⟨y,v⟩ := d.covers (b,i)
  exact ⟨y,by simp [mark,v,flipAt,h,s]⟩

theorem reveal (d : Design) (e : Extra) (m : Mask) (b : Bool) :
    (∃ i, flipAt d e m (b,i) = true) ↔ chosen m b = true := by
  obtain ⟨i,s⟩ := nzBit (signature d e)
  exact ⟨by rintro ⟨k,w⟩; exact (Bool.and_eq_true _ _ |>.mp w).1,
    fun h => ⟨i,by simp [flipAt,s,h]⟩⟩

theorem code_pair (d : Design) {e f : Extra} {m n : Mask}
    (u : underlying e = underlying f)
    (h : ∀ y, mark d y (.inr (.inr (e,m))) = mark d y (.inr (.inr (f,n)))) :
    e=f ∧ m=n := by
  have same (a : Bank) : flipAt d e m a = flipAt d f n a := by
    obtain ⟨y,s⟩ := d.covers a
    simpa only [mark,s,Bool.not_not] using congrArg Bool.not (h y)
  have eq (b : Bool) : chosen m b = chosen n b := by
    apply Bool.eq_iff_iff.mpr
    rw [← reveal d e,← reveal d f]
    simp only [same]
  have mn : m=n := by
    have ef := eq false
    have et := eq true
    rcases m with _|(_|_) <;> rcases n with _|(_|_) <;> first | rfl | contradiction
  obtain ⟨b,hb⟩ := one_chosen n
  refine ⟨code_unique d u (Subtype.ext ?_),mn⟩
  funext i
  simpa [flipAt,mn,hb] using same (b,i)

theorem identify (d : Design) {g h : Gate} (s : ∀ x, support x g = support x h)
    (t : ∀ y, mark d y g = mark d y h) : g=h := by
  rcases g with a|(u|⟨e,m⟩) <;> rcases h with b|(v|⟨f,n⟩)
  · exact congrArg Sum.inl (dense_ident s)
  · exact (incompatible (u:=a) (v:=v) s).elim
  · exact (incompatible (u:=a) (v:=underlying f) s).elim
  · exact (incompatible (u:=b) (v:=u) (fun x => (s x).symm)).elim
  · simp only [Sum.inr.injEq,Sum.inl.injEq]; exact thin_ident s
  · obtain ⟨y,z⟩ := code_seen d f n
    rw [← t] at z; simp [mark] at z
  · exact (incompatible (u:=b) (v:=underlying e) (fun x => (s x).symm)).elim
  · obtain ⟨y,z⟩ := code_seen d e m
    rw [t] at z; simp [mark] at z
  · simp only [Sum.inr.injEq,Prod.mk.injEq]
    exact code_pair d (thin_ident s) t
#print axioms identify
end Twenty
