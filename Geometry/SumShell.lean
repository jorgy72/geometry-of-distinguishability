import Geometry.SumCount
/-!
The optimal partition exists for every prescribed list of positive
window lengths. No hypothesis on admissible representations apart from
their lengths and sums is imposed.
-/
namespace SumDial
variable {k n i s t u v j : ℕ} {r f : ℕ → ℕ}

theorem term_le {l : List ℕ} (hx : i ∈ l) : i ≤ l.sum := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp hx with rfl|h
    · omega
    · have := ih h
      omega

theorem bounded_sum {l : List ℕ} (h : ∀ i ∈ l, i ≤ u) : l.sum ≤ l.length*u := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.sum_cons,List.length_cons,Nat.succ_mul]
    have u := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    have v := h a List.mem_cons_self
    omega

def shell (k : ℕ) (r : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | j+1,x => if x ≤ cap k r j then shell k r j x else j+1

def first (k : ℕ) (r : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => k * cap k r j + 1

theorem capmono (hk : 1 ≤ k) (r : ℕ → ℕ) : Monotone (cap k r) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [cap]
  exact le_trans (Nat.le_mul_of_pos_left _ hk) (Nat.le_add_right _ _)

theorem shell_color (hk : 1 ≤ k) (hj : j < n)
    (h : cap k r j < i) (hh : i ≤ cap k r (j+1)) : shell k r n i = j+1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [shell]
    by_cases e : n = j
    · subst n
      rw [if_neg (by omega)]
    · have u := capmono hk r (show j+1 ≤ n by omega)
      rw [if_pos (le_trans hh u)]
      exact ih (by omega)

theorem shell_forces (hk : 1 ≤ k) (hj : j < n)
    (h : k*cap k r j < s) (hs : s ≤ cap k r (j+1)) :
    Forces k (shell k r n) (j+1) s := by
  intro l hl val
  have e : ∃ i ∈ l, cap k r j < i := by
    by_contra hn
    have z : ∀ i ∈ l, i ≤ cap k r j := by
      intro i hi
      exact le_of_not_gt fun q => hn ⟨_,hi,q⟩
    have a := le_trans (bounded_sum z) (Nat.mul_le_mul_right _ hl)
    omega
  obtain ⟨x,hx,le⟩ := e
  have v := term_le hx
  exact ⟨x,hx,shell_color hk hj le (by omega)⟩

theorem achieve (hk : 2 ≤ k) (hp : ∀ j < n, 0 < r (j+1)) :
    Scheme k n r (shell k r n) (first k r) (cap k r) := by
  refine ⟨hk,?_,rfl,?_,?_,?_,?_⟩
  · suffices ∀ t, shell k r t 0 = 0 from this n
    intro t
    induction t with
    | zero => rfl
    | succ t ih => simp [shell, ih]
  · intro j _
    rw [first]
    have := Nat.le_mul_of_pos_left (cap k r j) (show 0 < k by omega)
    omega
  · intro j hj
    rw [first,cap]
    have := hp j hj
    omega
  · intro j _
    rw [first,cap]
    omega
  · intro j hj s lower upper
    rw [first] at lower
    exact shell_forces (by omega) hj lower upper

theorem capacity {M : ℕ} (hk : 2 ≤ k) (hp : ∀ j < n, 0 < r (j+1)) :
    (∃ f a b, Scheme k n r f a b ∧ b n ≤ M) ↔ cap k r n ≤ M := by
  constructor
  · rintro ⟨f,a,b,w,h⟩
    exact le_trans w.bound h
  · intro h
    exact ⟨_,_,_,achieve hk hp,h⟩

theorem geometric (k n : ℕ) (hv : 0 < k) : (k-1)*cap k (fun _ => 1) n + 1 = k^n := by
  induction n with
  | zero => simp [cap]
  | succ n ih =>
    rw [cap, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm, Nat.pow_succ, ← ih,
      Nat.add_mul, Nat.one_mul, Nat.mul_comm _ k]
    omega

end SumDial
