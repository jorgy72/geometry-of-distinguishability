import Geometry.Lane
/-! One binary sign stream controls two independent target coordinates. -/
namespace Mirror
noncomputable section
variable {d q n : ℕ} {p h x y u v e : ℝ}

def both (f : ℝ → ℝ) (a : Pair) : Pair := (f a.1,f a.2)
def deliver (h p : ℝ) (n : ℕ) (a : Pair) := both (undriven h p n) a
def coast (h p : ℝ) (a : Pair) := both (base h p) a
def turnMap (d : ℕ) (p : ℝ) := (base (H d) p)^[d]
def accuracy (m : ℕ) : ℝ := (985/1000)^m*(1/10)

theorem Anchor.tail_close (a : Anchor (d:ℝ) h p) (t : basin x) (z : basin y)
    (m : |x-y| ≤ e) (n : ℕ) : |undriven h p n x-undriven h p n y| ≤ e := by
  have s := secants.bounds (f:=(base h p)^[n]) (l:=floorRate d ^ n)
    (u:=roofRate d ^ n) (a.it_sec n) (pow_nonneg a.rates.1.le _)
    (pow_le_one₀ (a.rates.1.le.trans a.rates.2.1) a.rates.2.2) t z
  rw [undriven,undriven,← mul_sub,abs_mul,abs_of_pos a.pos]
  simpa only [one_mul] using mul_le_mul a.small.le (s.trans m) (abs_nonneg _) one_pos.le

theorem Tune.word (a : Tune d q p) (k : n ≤ d+1)
    (i : |x-gap d q| ≤ size d) (j : |y-gap d q| ≤ size d) (m : ℕ) :
    ∃ l : List Bool, l.length = m ∧ ∀ w : Pair, within w →
      near (accuracy m)
        (deliver (H d) p n (chain (turnMap d p) (eps d p) l w)) (x,y) := by
  have s := a.square
  obtain ⟨u,v,b,t,z⟩ := s.pair a.atp k i j
  have h := a.atp.ok
  obtain ⟨l,g,c⟩ := h.net s.drive m b
  refine ⟨l,g,?_⟩
  intro w mw
  have r := h.stay s.drive l mw
  have f := h.safe s.drive b
  have b1 := a.atp.tail_close r.1 f.1 (c w mw).1 n
  have b2 := a.atp.tail_close r.2 f.2 (c w mw).2 n
  unfold factor at t z
  rw [t] at b1
  rw [z] at b2
  exact ⟨b1,b2⟩

theorem both_it (f : ℝ → ℝ) (n : ℕ) (a : Pair) :
    (both f)^[n] a = both (f^[n]) a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih]
    simp only [both,Function.iterate_succ_apply']

theorem deliver_it (h p : ℝ) (n : ℕ) (a : Pair) :
    deliver h p 2 ((coast h p)^[n] a) = deliver h p (n+2) a := by
  rw [show n+2=2+n by omega]
  change deliver h p 2 ((both (base h p))^[n] a) = _
  rw [both_it]
  simp only [deliver,both,undriven,Function.iterate_add_apply]

#print axioms Tune.word
end
end Mirror
