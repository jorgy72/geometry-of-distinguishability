import Geometry.FirstDelay
namespace SumDial
variable {n : ℕ} {f c s : ℕ → ℕ}

private theorem forwardFib (n) : fib n ≤ fib (n+1) := by
  cases n with
  | zero => decide
  | succ n =>
    change fib (n+1) ≤ fib (n+2)
    rw [fib]
    omega

theorem envelope (i j : ℕ) :
    fib (i+j+4) ≤ price (gap (i+1)) (j+3) + 1 := by
  have a := gapPositive (i+1)
  induction j using Nat.strong_induction_on with
  | h j ih =>
    match j with
    | 0 | 1 =>
      match i with
      | 0 =>
        first
        | change fib 4 ≤ price 1 3+1;decide
        | change fib 5 ≤ price 1 4+1;decide
      | 1 =>
        first
        | change fib 5 ≤ price 1 3+1;decide
        | change fib 6 ≤ price 1 4+1;decide
      | i+2 =>
        have z : gap (i+2+1) = 2*fib (i+2) := gap_fib i
        have b := forwardFib i
        have c : fib (i+1) ≤ fib (i+2) := forwardFib (i+1)
        have h1 : fib (i+3)=fib (i+1)+fib (i+2) := fib.eq_3 (i+1)
        have h2 : fib (i+4)=fib (i+2)+fib (i+3) := fib.eq_3 (i+2)
        have h3 : fib (i+5)=fib (i+3)+fib (i+4) := fib.eq_3 (i+3)
        have h4 : fib (i+6)=fib (i+4)+fib (i+5) := fib.eq_3 (i+4)
        have h5 : fib (i+7)=fib (i+5)+fib (i+6) := fib.eq_3 (i+5)
        first
        | change fib (i+6) ≤ price (gap (i+2+1)) 3+1
          rw [z,priceRec _ 1,priceRec _ 0,price.eq_2,price.eq_1];omega
        | change fib (i+7) ≤ price (gap (i+2+1)) 4+1
          rw [z,priceRec _ 2,priceRec _ 1,priceRec _ 0,price.eq_2,price.eq_1];omega
    | j+2 =>
      have u := ih j (by omega)
      have v := ih (j+1) (by omega)
      have x : fib (i+(j+2)+4)=fib (i+j+4)+fib (i+(j+1)+4) := fib.eq_3 (i+j+4)
      have y : price (gap (i+1)) (j+2+3)=price (gap (i+1)) (j+3)+
          price (gap (i+1)) (j+1+3)+gap (i+1) := priceRec _ (j+3)
      omega

private theorem firstLate (s : ℕ → ℕ) (n) (h : turn n < s n) :
    turn 0 < s 0 ∨ ∃ i < n, s i ≤ turn i ∧ turn (i+1) < s (i+1) := by
  induction n with
  | zero => exact .inl h
  | succ n ih =>
    by_cases e : turn n < s n
    · rcases ih e with a|⟨i,l,t,p⟩
      · exact .inl a
      · exact .inr ⟨i,by omega,t,p⟩
    exact .inr ⟨n,by omega,by omega,h⟩

theorem Walk.early (w : Walk (n+2) f c s) (h : turn n < s n) :
    turn (n+2) + fib (n+3) ≤ s (n+2) + 1 := by
  rcases firstLate s n h with u|⟨i,hi,lo,late⟩
  · have a : turn (n+2) + 2*fib (n+3) ≤ s (n+2) := w.firstCost u (n+1) le_rfl
    omega
  · obtain ⟨k,e⟩ : ∃ k, n=i+k+1 := ⟨n-i-1,by omega⟩
    have b := w.bound i (by omega)
    have q := w.delay i (k+2) (by omega) (by omega) late
    have z := envelope i k
    rw [show n+3=i+k+4 by omega]
    change turn (n+2)+price (gap (i+1)) (k+3) ≤ s (n+2) at q
    omega

theorem sharpEarly :
    ∃ f s, ∀ n ≥ 2, Walk (n+2) f hue s ∧ turn n < s n ∧
                   s (n+2)+1 = turn (n+2)+fib (n+3) := by
  obtain ⟨f,w⟩ := forever 1
  refine ⟨f,delayed 1,?_⟩
  intro n hn
  have h := w (n+2)
  refine ⟨h,?_,?_⟩
  · have p : turn 2 < delayed 1 2 := by decide
    by_contra d
    have a := h.bound n (by omega)
    have b := h.prefix 2 n hn (by omega) (by omega)
    omega
  · have g : gap (1+1)=1 := rfl
    unfold delayed
    rw [g,show n+2-1=n+1 by omega,Nat.add_assoc,priceFib, Nat.mul_one]

#print axioms Walk.early
#print axioms sharpEarly
end SumDial
