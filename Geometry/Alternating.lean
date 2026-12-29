import Geometry.Walk

/-! A single binary word for each finite horizon achieves every lower bound. -/
namespace SumDial.Alternating
open List

def bit : ℕ → Bool
  | 0 => true
  | i+1 => !(bit i)

def link (i : ℕ) : List Bool := [!(bit i),bit i,bit i,!(bit i)]

def core : ℕ → List Bool
  | 0 => []
  | 1 => [true,false]
  | i+2 => core (i+1) ++ (link i ++ core i)

theorem size (i : ℕ) : (core i).length + 1 = turn i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    match i with
    | 0 => rfl
    | 1 => rfl
    | i+2 =>
      have u := ih i (by omega)
      have v := ih (i+1) (by omega)
      rw [core,turn]
      simp only [length_append,show (link i).length = 4 from rfl]
      omega

theorem period (i : ℕ) : link (i+2) = link i := by simp [link,bit]

theorem exchange (i : ℕ) :
    core (i+1) ++ (link i ++ core i) = core i ++ (link (i+1) ++ core (i+1)) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change core (i+2) ++ (link (i+1) ++ core (i+1)) =
      core (i+1) ++ (link (i+2) ++ core (i+2))
    rw [period,core.eq_3 i,append_assoc,append_assoc,← ih]

def flip (l : List Bool) := l.reverse.map Bool.not

theorem flip_ap (a b) : flip (a ++ b) = flip b ++ flip a := by
  simp [flip]

theorem flip_link (i : ℕ) : flip (link i) = link (i+1) := by
  simp [flip,link,bit]

theorem anti (i : ℕ) : flip (core i) = core i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    match i with
    | 0 => rfl
    | 1 => rfl
    | i+2 =>
      rw [core,flip_ap,flip_ap,ih i (by omega),ih (i+1) (by omega),flip_link,
        append_assoc,exchange]

def panel (i : ℕ) := core i ++ [bit i]

theorem next (i : ℕ) : panel i <+: core (i+1) := by
  cases i with
  | zero => exact ⟨[false],rfl⟩
  | succ i =>
    refine ⟨[bit i,bit i,!(bit i)] ++ core i, ?_⟩
    simp [panel,core,link,bit]

theorem pfx (i n : ℕ) (h : i ≤ n) : panel i <+: panel n := by
  induction n with
  | zero =>
    have e : i=0 := by omega
    subst i
    exact ⟨[],by simp⟩
  | succ n ih =>
    by_cases u : i ≤ n
    · exact (ih u).trans ((next n).trans (prefix_append _ _))
    · rw [show i=n+1 by omega]

theorem opposite (i j : ℕ) (h : j < (core i).length) :
    (core i)[j] = !(core i)[(core i).length - 1 - j]'(by omega) := by
  have w : j < (flip (core i)).length := by rw [anti]; exact h
  have eq : (core i)[j] = (flip (core i))[j] := by
    exact List.IsPrefix.getElem (by rw [anti]) h
  rw [eq]
  simp only [flip,getElem_map,getElem_reverse]

def color (v : Bool) : ℕ := if v then 1 else 2

def paint (n t : ℕ) : ℕ :=
  if t = 0 then 0 else color ((panel n).getD (t-1) false)

theorem atPos {n i j : ℕ} (hi : i ≤ n) (hj : j < (panel i).length) :
    paint n (j+1) = color ((panel i)[j]) := by
  have eq := (pfx i n hi).getElem hj
  rw [paint,if_neg (by omega),Nat.add_sub_cancel,getD_eq_getElem?_getD,
      getElem?_eq_getElem (lt_of_lt_of_le hj (pfx i n hi).length_le),eq]
  rfl

theorem atCore {n i j : ℕ} (hi : i ≤ n) (hj : j < (core i).length) :
    paint n (j+1) = color ((core i)[j]) := by
  rw [atPos hi (show j < (panel i).length by simp [panel];omega)]
  simp only [panel,getElem_append_left hj]

theorem atEnd {n i : ℕ} (hi : i ≤ n) :
    paint n (turn i) = color (bit i) := by
  rw [← size,atPos hi (show (core i).length < (panel i).length by simp [panel])]
  simp [panel,getElem_append_right (le_refl _)]

theorem pairs {n i : ℕ} (hi : i ≤ n) (u v : ℕ) (e : u+v=turn i) :
    paint n u = color (bit i) ∨ paint n v = color (bit i) := by
  cases u with
  | zero => rw [show v = turn i from by omega]; exact Or.inr (atEnd hi)
  | succ u =>
    cases v with
    | zero => rw [show u + 1 = turn i from by omega]; exact Or.inl (atEnd hi)
    | succ v =>
      have h := size i
      have e1 : u < (core i).length := by omega
      have e2 : v < (core i).length := by omega
      have twin : (core i)[u] = !(core i)[v] := by
        have q := opposite i u e1
        simpa only [show (core i).length - 1 - u = v by omega] using q
      rw [atCore hi e1,atCore hi e2,twin]
      cases (core i)[v] <;> cases bit i <;> simp

theorem forces {n i : ℕ} (hi : i ≤ n) : Forces 2 (paint n) (color (bit i)) (turn i) := by
  intro l len sm
  have sz := size i
  cases l with
  | nil =>
    simp at sm
    omega
  | cons u l =>
    cases l with
    | nil =>
      simp at sm
      exact ⟨u,by simp,sm.symm ▸ atEnd hi⟩
    | cons v l =>
      cases l with
      | nil =>
        simp at sm
        rcases pairs hi u v sm with e|e
        · exact ⟨u,by simp,e⟩
        · exact ⟨v,by simp,e⟩
      | cons w l => simp at len

theorem inc (i : ℕ) : turn i < turn (i+1) := by
  cases i with
  | zero => exact Nat.lt_succ_of_lt (Nat.lt_succ_self 1)
  | succ i =>
    change turn (i+1) < turn (i+2)
    rw [turn.eq_3 i]
    omega

theorem build (n : ℕ) : Walk n (paint n) (fun j => color (bit j)) turn where
  blank := by simp [paint]
  nonzero := Nat.zero_lt_succ _
  positive i _ := by cases bit i <;> simp [color]
  inc i _ := inc i
  change i _ := by rw [bit.eq_2 i]; cases bit i <;> decide
  forced i hi := forces hi

theorem exactSize (n M : ℕ) :
    (∃ f c s, Walk n f c s ∧ s n ≤ M) ↔ 2*fib (n+3) ≤ M+3 := by
  rw [← turn_fib]
  constructor
  · rintro ⟨f,c,s,w,h⟩
    have := w.bound n le_rfl
    omega
  · intro h
    exact ⟨_,_,_,build n,by omega⟩

#print axioms exactSize
end SumDial.Alternating
