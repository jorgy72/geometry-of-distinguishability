import Geometry.Interpolate
/-! When the number of cases exceeds the horizon by at most five,
a single supporting slope controls both subintervals. -/
open Finset
namespace Timing
variable {g : ℕ → ℕ} {n : ℕ}

theorem support (g : ℕ → ℕ) (n : ℕ) :
    ∃ i ≤ n, (∀ k ≤ n, g k + 2*i ≤ g i + 2*k) ∧
       ∀ k, k<i → g k + 2*i < g i + 2*k := by
  let H (k : ℕ) : ℤ := (g k : ℤ) - 2*(k:ℤ)
  have u : (range (n+1)).Nonempty := ⟨0,mem_range.mpr (by omega)⟩
  obtain ⟨v,hv,m⟩ := exists_max_image _ H u
  let X := (range (n+1)).filter (fun k => H k = H v)
  have z : X.Nonempty := ⟨v,mem_filter.mpr ⟨hv,rfl⟩⟩
  let i := X.min' z
  have im : i ∈ X := min'_mem X z
  obtain ⟨ir,e⟩ := mem_filter.mp im
  have b : i ≤ n := Nat.le_of_lt_succ (mem_range.mp ir)
  refine ⟨i,b,?_,?_⟩
  · intro k kn
    have cap := m k (mem_range.mpr (by omega))
    dsimp [H] at cap e
    omega
  intro k ki
  have kr : k ∈ range (n+1) := mem_range.mpr (by omega)
  have ne : H k ≠ H v := by
    intro a
    have b : i ≤ k := min'_le X k (mem_filter.mpr ⟨kr,a⟩)
    omega
  have c := m k kr
  dsimp [H] at c e ne
  omega

variable {P : Type} [DecidableEq P] {f : Finset P → ℕ}

theorem Curve.left_chord (F : Curve f g n) (small : g n ≤ n+5)
    {i : ℕ} (b : i ≤ n)
    (left : ∀ k, k<i → g k + 2*i < g i + 2*k) :
    Chord g 0 i := by
  intro k _ ki t
  rw [F.zero,zero_add,Nat.sub_zero]
  by_cases z : k=0
  · left; simp [z,F.zero]
  by_cases e : k=i
  · right; simp [e]
  have below := left k (by omega)
  have top := F.gain b le_rfl
  by_cases lo : t ≤ 2
  · right
    have := Nat.mul_le_mul_left (i-k) lo
    omega
  by_cases w : g k ≤ k*t
  · exact Or.inl w
  right
  have q := Nat.mul_le_mul_left k (show 3 ≤ t by omega)
  have kk : k=1 := by omega
  have ii : i=2 := by omega
  subst k
  subst i
  simp only [one_mul] at w
  rw [show 2-1=1 by rfl,one_mul]
  omega

theorem Curve.right_chord (F : Curve f g n)
    {i : ℕ} (strong : ∀ k≤n, g k + 2*i ≤ g i + 2*k) :
    Chord g i n := by
  intro k ik kn t
  have h := strong k kn
  by_cases lo : t ≤ 1
  · right
    have := Nat.mul_le_mul_left (n-k) lo
    have u := F.gain kn le_rfl
    omega
  left
  have := Nat.mul_le_mul_left (k-i) (show 2 ≤ t by omega)
  omega

theorem Curve.one (F : Curve f g n) (small : g n ≤ n+5)
    {i : ℕ} (b : i ≤ n) (strong : ∀ k≤n, g k + 2*i ≤ g i + 2*k)
    (left : ∀ k, k<i → g k + 2*i < g i + 2*k)
    {B : Finset ℕ} (use : At n B i) (can : Possible f g n B) :
    Perfect f g n := by
  obtain ⟨a,t,m⟩ := can
  have o := t 0 (Nat.zero_le n) (Or.inl rfl)
  have w := t i b use
  have z := t n le_rfl (Or.inr (Or.inl rfl))
  have L := F.bridge (Nat.zero_le i) b (m 0 i (Nat.zero_le i) b (Or.inl rfl) use)
    o.1 w.1 o.2 w.2 (F.left_chord small b left)
  have R := F.bridge b le_rfl (m i n b le_rfl use (Or.inr (Or.inl rfl)))
    w.1 z.1 w.2 z.2 (F.right_chord strong)
  have e : a 0 = ∅ := card_eq_zero.mp o.1
  rw [e] at L
  exact ⟨a n,L.merge R (Nat.zero_le i) b⟩

end Timing
