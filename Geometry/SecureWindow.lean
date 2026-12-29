import Geometry.Secant
/-! Stable projection and exclusion of shorter actions in scaled coordinates. -/
open Real
noncomputable section
namespace Coedit

def NearT (p q : ℝ) := |p-T| ≤ 1/1000000 ∧ |q+T| ≤ 1/1000000
def Small (x : ℝ) := |x| ≤ 11/10
def Turn (t : ℝ) := t=T ∨ t=-T
def Cross (s u v : ℝ) := (s ≤ u ∧ v ≤ -s) ∨ (u ≤ -s ∧ s ≤ v)

theorem Turn.neg {t : ℝ} (r : Turn t) : Turn (-t) := by
  rcases r with r|r
  · exact Or.inr (congrArg Neg.neg r)
  · exact Or.inl (by rw [r,neg_neg])

theorem Cross.flip {s u v : ℝ} (r : Cross s u v) : Cross s (-u) (-v) := by
  rcases r with ⟨a,b⟩|⟨a,b⟩
  · right; constructor <;> linarith
  · left; constructor <;> linarith

theorem cross_gap {s u v L U : ℝ} (r : Cross s u v)
    (a : -2*s < L) (b : U < 2*s) (c : L ≤ u-v) (d : u-v ≤ U) : False := by
  rcases r with ⟨u1,v1⟩|⟨u1,v1⟩ <;> linarith

theorem score_swap (p x z t : ℝ) : score p x z t = -score x p z (-t) := by
  rw [score,score,sub_neg_eq_add,← sub_eq_add_neg,tanh_neg]
  ring

theorem args {p q z t : ℝ} (a : NearT p q) (b : Small z) (c : Turn t) :
    |p-z-t| ≤ 3 ∧ |q-z-t| ≤ 3 := by
  have A := abs_le.mp a.1
  have B := abs_le.mp a.2
  have C := abs_le.mp b
  rcases c with rfl|rfl <;> unfold T at * <;>
    constructor <;> apply abs_le.mpr <;> constructor <;> linarith

theorem arg {x z t : ℝ} (a : Small x) (b : Small z) (c : Turn t) :
    |x-z+t| ≤ 3 := by
  have A := abs_le.mp a
  have B := abs_le.mp b
  rcases c with rfl|rfl <;> unfold T <;> apply abs_le.mpr <;> constructor <;> linarith

theorem robustGap {u v e : ℝ} (a : |u| ≤ 3) (b : |v| ≤ 3)
    (e0 : 0 ≤ e) (e1 : e ≤ 1/1000000)
    (r : 2*g-e ≤ tanh u - tanh v) : 2*T-1000*e ≤ u-v := by
  have h : v ≤ u := Dials.increasing.le_iff_le.mp (by linarith [gbounds.1])
  have w := Dials.centered u v
  rw [abs_of_nonneg (sub_nonneg.mpr (Dials.increasing.monotone h)),
      abs_of_nonneg (sub_nonneg.mpr h)] at w
  have k : |(u-v)/2| ≤ 3 := abs_le.mpr (by
    constructor <;> linarith [abs_le.mp a,abs_le.mp b])
  have l := robust (x := T) (by rw [abs_of_pos Tpos];norm_num [T]) k (e := e/2) (by linarith)
    (by unfold g at r;linarith)
  linarith

theorem span {p q z t : ℝ} (a : NearT p q) (b : Small z) (c : Turn t) :
    4/10000 ≤ tanh (p-z-t)-tanh (q-z-t) ∧
    tanh (p-z-t)-tanh (q-z-t) ≤ 2*g + 2/1000000 := by
  have A := abs_le.mp a.1
  have B := abs_le.mp a.2
  have C := args a b c
  have U : 48/100 ≤ p-q := by unfold T at *;linarith
  refine ⟨?_,?_⟩
  · have v := secant C.1 C.2 (by linarith)
    linarith
  · have v := Dials.centered (p-z-t) (q-z-t)
    rw [abs_of_nonneg (show 0 ≤ (p-z-t)-(q-z-t) by linarith)] at v
    have d := abs_le.mp (Dials.contraction (((p-z-t)-(q-z-t))/2) T)
    rw [abs_le] at v
    have f : |((p-z-t)-(q-z-t))/2-T| ≤ 1/1000000 := by
      apply abs_le.mpr; constructor <;> linarith
    unfold g
    linarith

theorem noAux {p q t : ℝ} (a : NearT p q) (c : Turn t) :
    tanh (p-0-t) - tanh (q-0-t) < 48/100 := by
  have ap := abs_le.mp (Dials.contraction (p-0-t) (T-t))
  have aq := abs_le.mp (Dials.contraction (q-0-t) (-T-t))
  rw [show p-0-t-(T-t)=p-T by ring] at ap
  rw [show q-0-t-(-T-t)=q+T by ring] at aq
  have v : tanh (T-t)-tanh (-T-t) < 47/100 := by
    rcases c with h|h
    · rw [h,sub_self,tanh_zero,show -T-T=-(2*T) by ring,tanh_neg,zero_sub,neg_neg]
      exact tanh_two
    · rw [h,sub_self,tanh_zero,sub_zero,show T- -T=2*T by ring]
      exact tanh_two
  linarith only [ap,aq,v,a.1,a.2]

theorem twoNatural {p q r u z t s : ℝ} (a : NearT p q)
    (b : NearT r u) (c : Small z) (d : Turn t)
    (l : g - 1/1000000 ≤ s) :
    ¬Cross s (score p r z t) (score q u z t) := by
  have e := span a c d
  have f := span b c d.neg
  rw [sub_neg_eq_add,sub_neg_eq_add] at f
  unfold Cross score
  rintro (⟨a₁,a₂⟩|⟨a₁,a₂⟩) <;> linarith [e.1,e.2,f.1,f.2]

theorem windowStable {p q x z t e s : ℝ} (a : NearT p q)
    (b : Small x) (d : Small z) (c : Turn t)
    (e0 : 0 ≤ e) (e1 : e ≤ 1/1000000) (l : g-e ≤ s)
    (r : Cross s (score p x z t) (score q x z t)) :
    z ≠ 0 ∧ q+T-1000*e ≤ x+t ∧ x+t ≤ p-T+1000*e := by
  have w : s ≤ score p x z t ∧ score q x z t ≤ -s := by
    rcases r with r|⟨u,v⟩
    · exact r
    · unfold score at u v
      exfalso
      linarith [(span a d c).1,gbounds.1]
  rcases w with ⟨u,v⟩
  unfold score at u v
  refine ⟨?_,?_⟩
  · intro ze
    subst z
    linarith [noAux a c,gbounds.1]
  have ⟨kp,kq⟩ := args a d c
  have kx := arg b d c
  rcases c with rfl|rfl
  · change s ≤ _-_+g at u
    change _-_+g ≤ -s at v
    have f := robust kx kp e0 (by linarith)
    have j := robustGap kx kq e0 e1 (by linarith)
    constructor <;> linarith
  · rw [tanh_neg] at u v
    unfold g at l
    have f := robust kq kx e0 (by linarith)
    have j := robustGap kp kx e0 e1 (by unfold g;linarith)
    constructor <;> linarith

theorem fill {p q x e s : ℝ} (a : NearT p q)
    (b : Small x) (e0 : 0 ≤ e) (l : s ≤ g+e)
    (lo : q+T+1000*e ≤ x+T) (hi : x+T ≤ p-T-1000*e) :
    s ≤ score p x x T ∧ score q x x T ≤ -s := by
  have h := args a b (t:=T) (Or.inl rfl)
  have ab : |T| ≤ 3 := by rw [abs_of_pos Tpos]; norm_num [T]
  have an : |-T| ≤ 3 := by rwa [abs_neg]
  have u := secant h.1 ab (by linarith)
  have v := secant an h.2 (by linarith)
  rw [tanh_neg] at v
  unfold g at l
  simp only [score,sub_self,zero_add,sub_add_cancel]
  constructor <;> linarith
end Coedit
