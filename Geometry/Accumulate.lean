import Geometry.Launch
namespace SumDial
variable {n : ℕ} {f c s r : ℕ → ℕ}

/-- Extra expenditure k steps after the undelayed prefix. -/
def price (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => d
  | j+2 => price d j + price d (j+1) + d

theorem priceRec (d j) : price d (j+2) = price d j + price d (j+1) + d := price.eq_3 _ _

theorem priceFib (d j) : price d j + d = fib (j+2)*d := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    match j with
    | 0 => rw [show fib 2=1 from rfl,one_mul,price,zero_add]
    | 1 => rw [show fib 3=2 from rfl,Nat.two_mul,price]
    | j+2 =>
      have a := ih j (by omega)
      have b := ih (j+1) (by omega)
      rw [priceRec,show fib (j+2+2)=fib (j+2)+fib (j+1+2) from fib.eq_3 _,Nat.add_mul]
      omega

theorem priceSmall (i k) :
    turn (i+k) + price (gap (i+1)) k + gap (i+1) ≤ turn (i+k+1) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 =>
      rw [Nat.add_zero,price]
      have := gapCost i
      omega
    | 1 =>
      rw [price]
      have j : turn (i+1+1) = turn i + turn (i+1) + 3 := turnRec i
      have := gapBig i
      omega
    | k+2 =>
      have x := ih k (by omega)
      have y := ih (k+1) (by omega)
      change turn (i+k+1) + price (gap (i+1)) (k+1) + gap (i+1) ≤ turn (i+k+2) at y
      rw [← Nat.add_assoc,priceRec]
      have a := turnRec (i+k)
      have b : turn (i+k+2+1) = turn (i+k+1)+turn (i+k+2)+3 := turnRec (i+k+1)
      omega

/-- A local inequality can be paid directly, or using accumulated excess
at the two preceding positions. -/
def Paid (d k x y p : ℕ) : Prop :=
    price d k ≤ x ∧ price d (k+1) ≤ y ∧
    ((d ≤ p ∧ price d (k+1) + p ≤ y+d) ∨
     (price d k+d ≤ x ∧ price d (k+1)+d ≤ y))

theorem Paid.next {d k x y p q z}
    (st : Paid d k x y p) (step : z = x+y+q)
    (down : q < p → 3*d ≤ p) : Paid d (k+1) y z q := by
  unfold Paid at *
  rw [show price d (k+1+1) = price d k+price d (k+1)+d from priceRec d k]
  omega

theorem fullDelay (w : Walk n f c r) (cl : Closed n f c r) (endp : r n < turn (n+1))
    (i k) (h : i+k+1 ≤ n)
    (small : gap (i+1) ≤ rise r i ∧ over r (i+1) = over r i + rise r i ∨
     2*gap (i+1) ≤ over r i ∧ 2*gap (i+1) ≤ over r (i+1)) :
    Paid (gap (i+1)) k (over r (i+k)) (over r (i+k+1)) (rise r (i+k)) := by
  induction k with
  | zero =>
    change Paid (gap (i+1)) 0 (over r i) (over r (i+1)) (rise r i)
    unfold Paid
    rw [price.eq_1,price.eq_2]
    omega
  | succ k ih =>
    change Paid (gap (i+1)) (k+1) (over r (i+k+1)) (over r (i+k+2)) (rise r (i+k+1))
    apply (ih (by omega)).next (w.develop (i+k) h)
    intro e
    have z := w.drop cl endp (i+k) h e
    have m := turnMono i (i+k) (by omega)
    have b := gapBig i
    omega

theorem Walk.delay (w : Walk n f c s) (i k) (h : i+k+1 = n)
    (tight : s i = turn i) (late : turn (i+1) < s (i+1)) :
    turn n + price (gap (i+1)) (k+1) ≤ s n := by
  subst n
  have b := priceSmall i (k+1)
  rw [← Nat.add_assoc] at b
  by_cases e : turn (i+k+1+1) ≤ s (i+k+1)
  · omega
  obtain ⟨r,z,u,ge,cl⟩ := w.close
  have en : r (i+k+1) < turn (i+k+1+1) := by omega
  have a := sameStep w z i (by omega) tight ge cl en
  have l := startCost w z i (by omega) tight late ge a
  have j := (fullDelay z cl en i k (by omega) l).2.1
  unfold over at j
  have bound := w.bound (i+k+1) le_rfl
  omega

#print axioms Walk.delay
end SumDial
