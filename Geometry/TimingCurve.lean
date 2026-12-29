import Geometry.OnePeak
/-! Diminishing returns turn single-loss orders into pointwise
curvature. Only the ordered-prefix property and the marginal envelope
are used. -/
namespace Timing
open Finset
variable {P : Type} [DecidableEq P] {f : Finset P → ℕ}
variable {g : ℕ → ℕ} {n d t : ℕ}

omit [DecidableEq P] in
theorem move {a : ℕ → Finset P} (ord : Order f g n a)
    (lo : 0<t) (hi : t<n) {u : Finset P}
    (card : u.card = t) (left : a (t-1) ⊆ u) (right : u ⊆ a (t+1)) :
    Order f g n (fun i => if i=t then u else a i) := by
  refine ⟨?_,?_,by simpa [hi.ne'] using ord.2.2⟩
  · intro i h
    dsimp only
    split
    · omega
    exact ord.1 _ h
  intro i j ij jn
  dsimp only
  split_ifs with it jt jt
  · exact Subset.rfl
  · exact Subset.trans right (ord.2.1 _ _ (by omega) jn)
  · exact Subset.trans (ord.2.1 _ _ (by omega) (by omega)) left
  exact ord.2.1 i j ij jn

theorem Curve.bend (F : Curve f g n) (D : Barrier f g n d) (pos : 0<d)
    (lo : 0<t) (hi : t<n) (s : Single f g n t) :
    g (t-1)+g (t+1)+2*d ≤ 2*g t := by
  obtain ⟨a,ord,u⟩ := s
  have tight : ∀ k≤n, k≠t → f (a k) = g k := by
    intro k kn ne
    have c := ord.1 k kn
    have w := F.cap (a k) (by omega)
    rw [c] at w
    by_cases e : k=0
    · subst k
      rw [F.zero] at w ⊢
      omega
    by_cases r : k=n
    · subst k; exact ord.2.2
    have z := u k (by omega) (by omega) ne
    unfold loss at z
    omega
  have ta := tight (t-1) (by omega) (by omega)
  have tb := tight (t+1) hi (by omega)
  have c := ord.1 (t-1) (by omega)
  have e := ord.1 (t+1) hi
  have bound : f (a (t+1)) ≤ f (a (t-1)) +
      ((a (t+1)).card - (a (t-1)).card) * (g t - d - g (t-1)) := by
    apply F.sub (ord.2.1 _ _ (by omega) hi)
    intro p w z
    let S := insert p (a (t-1))
    have r : S.card=t := by
      rw [show S=insert p (a (t-1)) by rfl,card_insert_of_not_mem z,c,
        Nat.sub_add_cancel lo]
    have a' := move ord lo hi r (subset_insert _ _)
      (insert_subset w (ord.2.1 _ _ (by omega) hi))
    obtain ⟨i,l,h,maj⟩ := D _ a'
    unfold loss at maj
    by_cases v : i=t
    · subst i
      simp only [if_true] at maj
      change f S ≤ _
      omega
    simp only [if_neg v,tight i h.le v] at maj
    omega
  have growth := F.rise t hi
  have gprev := F.rise (t-1) (by omega)
  rw [Nat.sub_add_cancel lo] at gprev
  rw [c,e,ta,tb,show t+1-(t-1)=2 by omega] at bound
  omega

def Curved (g : ℕ → ℕ) (n d : ℕ) :=
  ∀ t, 0<t → t<n → g (t-1)+g (t+1)+2*d ≤ 2*g t

theorem Curved.slopes (q : Curved g n d)
    {c i : ℕ} (r : g (n-1)+c ≤ g n) (l : 0<i) (h : i≤n) :
    g (i-1)+c+2*(n-i)*d ≤ g i := by
  induction h using Nat.decreasingInduction with
  | self => simpa using r
  | of_succ k kn ih =>
    specialize ih (by omega)
    rw [Nat.add_sub_cancel] at ih
    have u := q k l kn
    rw [show n-k=n-(k+1)+1 by omega]
    rw [Nat.mul_add,mul_one,Nat.add_mul]
    omega

theorem Curved.sum (q : Curved g n d)
    {c : ℕ} (r : g (n-1)+c ≤ g n) {i j : ℕ} (l : i≤j) (h : j≤n) :
    g i+(j-i)*c+(j-i)*(n-j+(n-i)-1)*d ≤ g j := by
  induction j,l using Nat.le_induction with
  | base => simp
  | succ j lj ih =>
    specialize ih (by omega)
    have u := q.slopes (i:=j+1) r (by omega) h
    rw [Nat.add_sub_cancel] at u
    have step : (j+1-i)*(n-(j+1)+(n-i)-1)*d =
        (j-i)*(n-j+(n-i)-1)*d + 2*(n-(j+1))*d := by
      rw [show j+1-i=j-i+1 by omega,
        show n-j+(n-i)-1=(j-i)+2*(n-(j+1))+1 by omega,
        show n-(j+1)+(n-i)-1=(j-i)+2*(n-(j+1)) by omega]
      ring
    rw [step,show j+1-i=j-i+1 by omega,Nat.add_mul,one_mul]
    omega

theorem Curved.mass (q : Curved g n d) {c : ℕ} (r : g (n-1)+c ≤ g n) :
    n*c+n*(n-1)*d ≤ g n := by
  have t := q.sum r (Nat.zero_le _) le_rfl
  simp only [Nat.sub_zero,Nat.sub_self,zero_add] at t
  omega

theorem Curved.square (q : Curved g n 1) (r : g (n-1)<g n) (e : g n = n*n)
    {i : ℕ} (h : i≤n) : g i + (n-i)*(n-i) = n*n := by
  have p := q.sum (c:=1) r (Nat.zero_le i) h
  have t := q.sum (c:=1) r h le_rfl
  simp only [Nat.sub_zero,Nat.sub_self,zero_add,mul_one] at t p
  by_cases z : i=n
  · subst i; simp [e]
  have e1 : (n-i)*(n-i-1)+(n-i)=(n-i)*(n-i) := by
    rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
  have e2 : i*(n-i+n-1)+i+(n-i)*(n-i)=n*n := by
    rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
    have z : n-i+i=n := by omega
    have eq : i*(n-i+n)+(n-i)*(n-i) = (n-i+i)*(n-i)+i*n := by ring
    rw [eq,z,Nat.mul_comm i n,← Nat.mul_add,z]
  omega

end Timing
