import Geometry.Sigmoid
import Mathlib.Data.Finset.Image

/-! Interleaving two projections in one list of signs. -/
open Real
noncomputable section
namespace Dials

def drive (r d : ℝ) (x : ℝ × ℝ) (u : Bool) :=
  (tanh (r*x.2 + if u then d else -d), tanh x.1)

def history (r d : ℝ) (w : List Bool) : ℝ × ℝ :=
  (w.reverse).foldl (drive r d) (0,0)

def branch (r d : ℝ) (e : Bool) (x : ℝ) :=
  tanh (r*tanh x + if e then d else -d)

theorem pair_step (r d : ℝ) (u v : Bool) (w : List Bool) (x y : ℝ)
    (h : history r d w = (x,tanh y)) :
    history r d (u::v::w) = (branch r d u x,tanh (branch r d v y)) := by
  unfold history at h ⊢
  simp only [List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil,h]
  rfl

def projection (r d : ℝ) : ℕ → Finset ℝ
  | 0 => {0}
  | m+1 => (projection r d m).image (branch r d true) ∪
      (projection r d m).image (branch r d false)

theorem projection_mem {r d x : ℝ} {m : ℕ} :
    x ∈ projection r d (m+1) ↔ ∃ v z, z ∈ projection r d m ∧ branch r d v z = x := by
  rw [projection,Finset.mem_union,Finset.mem_image,Finset.mem_image]
  constructor
  · rintro (p|p)
    · exact ⟨true,p⟩
    · exact ⟨false,p⟩
  · rintro ⟨u,h⟩
    cases u with
    | true => exact .inl h
    | false => exact .inr h

theorem products (r d : ℝ) (m : ℕ) (x y : ℝ) :
    (∃ w : List Bool, w.length=2*m ∧ history r d w=(x,y)) ↔
    x ∈ projection r d m ∧ y ∈ (projection r d m).image tanh := by
  induction m generalizing x y with
  | zero =>
    simp [projection,history,eq_comm]
    change ((0:ℝ),(0:ℝ)) = (x,y) ↔ _
    exact ⟨fun h => ⟨(Prod.mk.inj h).1.symm,(Prod.mk.inj h).2.symm⟩,
      fun ⟨a,b⟩ => Prod.ext a.symm b.symm⟩
  | succ m ih =>
    constructor
    · rintro ⟨w,hw,eq⟩
      obtain _|⟨u,_|⟨v,w⟩⟩ := w
      · simp at hw
      · simp at hw; omega
      have h₁ := (ih (history r d w).1 (history r d w).2).mp
        ⟨w,by simp at hw; omega,by simp⟩
      obtain ⟨s,b,t⟩ := Finset.mem_image.mp h₁.2
      have h₂ : history r d w = ((history r d w).1,tanh s) := by rw [t]
      have z := (pair_step _ _ u v _ _ _ h₂).symm.trans eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj z
      exact ⟨projection_mem.mpr ⟨u,_,h₁.1,rfl⟩,
        Finset.mem_image.mpr ⟨_,projection_mem.mpr ⟨v,_,b,rfl⟩,rfl⟩⟩
    · rintro ⟨e,f⟩
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp f
      obtain ⟨u,a,ha,rfl⟩ := projection_mem.mp e
      obtain ⟨v,b,hb,rfl⟩ := projection_mem.mp hz
      obtain ⟨w,len,h⟩ := (ih a (tanh b)).mpr ⟨ha,Finset.mem_image_of_mem _ hb⟩
      exact ⟨u::v::w,by simp [len]; omega,pair_step _ _ _ _ w a b h⟩

abbrev phi := branch (3/4) (1/8)

theorem phi_cont (u : Bool) : Continuous (phi u) := by
  unfold phi branch
  exact cont.comp ((continuous_const.mul cont).add continuous_const)

theorem contract (u : Bool) (a b : ℝ) :
    |phi u a - phi u b| ≤ 3/4 * |a-b| := by
  unfold phi branch
  refine le_trans (contraction _ _) ?_
  rw [add_sub_add_right_eq_sub,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3/4)]
  exact mul_le_mul_of_nonneg_left (contraction a b) (by norm_num)

theorem tanh_quarter : 2/9 ≤ tanh (1/4) := by
  have p := tanh_pos (x:=1/4) (by norm_num)
  nlinarith [tanh_square_lower (1/4)]

theorem positive_branch {x : ℝ} (l : 0 ≤ x) (h : x ≤ 1/4) :
    ∃ a : ℝ, |a| ≤ 1/4 ∧ phi true a = x := by
  have lo : phi true (-(1/4)) ≤ 0 := by
    simp only [phi,branch,if_true,tanh_neg]
    rw [← Real.tanh_zero]
    exact increasing.monotone (by linarith [tanh_quarter])
  have hi : 1/4 ≤ phi true (1/4) := by
    have y : 1/4 ≤ tanh (7/24) := by
      have z : (0:ℝ)<7/24 := by norm_num
      nlinarith [tanh_pos z,tanh_square_lower (7/24)]
    exact y.trans (increasing.monotone (by simp only [if_true]; linarith [tanh_quarter]))
  obtain ⟨a,ha,e⟩ := intermediate_value_Icc (show -(1:ℝ)/4 ≤ 1/4 by norm_num)
    (phi_cont true).continuousOn (show x ∈ Set.Icc _ _ from
      ⟨by rw [neg_div]; exact lo.trans l,h.trans hi⟩)
  exact ⟨a,abs_le.mpr ⟨by linarith [ha.1],ha.2⟩,e⟩

theorem preimage_phi {x : ℝ} (hx : |x| ≤ 1/4) :
    ∃ u a, |a| ≤ 1/4 ∧ phi u a = x := by
  obtain ⟨l,r⟩ := abs_le.mp hx
  rcases le_total 0 x with h|h
  · exact ⟨true,positive_branch h r⟩
  · obtain ⟨a,c,p⟩ := positive_branch (x:=-x) (by linarith) (by linarith)
    refine ⟨false,-a,by rwa [abs_neg],?_⟩
    have e : phi false (-a) = -(phi true a) := by
      simp only [phi,branch,if_true,Bool.false_eq_true,if_false,tanh_neg]
      rw [← Real.tanh_neg (3/4 * tanh a + 1/8)]
      apply congrArg Real.tanh
      ring
    rw [e,p,neg_neg]

theorem net_of_signs (m : ℕ) {x : ℝ} (hx : |x| ≤ 1/4) :
    ∃ a ∈ projection (3/4) (1/8) m, |a-x| ≤ (3/4)^m / 4 := by
  induction m generalizing x with
  | zero => exact ⟨0,by simp [projection],by simpa using hx⟩
  | succ m ih =>
    obtain ⟨u,b,bb,rfl⟩ := preimage_phi hx
    obtain ⟨v,h,e⟩ := ih bb
    refine ⟨phi u v,projection_mem.mpr ⟨u,v,h,rfl⟩,(contract u v b).trans ?_⟩
    rw [pow_succ]
    linarith

theorem reach (m : ℕ) {x y : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 5/32)
    (y0 : 0 ≤ y) (y1 : y ≤ 5/32) :
    ∃ w : List Bool, w.length = 2*m ∧
    |(history (3/4) (1/8) w).1-x| ≤ (3/4)^m / 4 ∧
    |(history (3/4) (1/8) w).2-y| ≤ (3/4)^m / 4 := by
  obtain ⟨z,hz,rfl⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1/4 by norm_num)
    cont.continuousOn (show y ∈ Set.Icc _ _ from
      ⟨by rw [tanh_zero]; exact y0,by linarith [tanh_quarter]⟩)
  obtain ⟨a,ha,p⟩ := net_of_signs m (x:=x) (by rw [abs_of_nonneg x0]; linarith)
  obtain ⟨b,hb,q⟩ := net_of_signs m (x:=z) (by rw [abs_of_nonneg hz.1]; exact hz.2)
  obtain ⟨w,t,u⟩ := (products _ _ m a (tanh b)).mpr ⟨ha, Finset.mem_image_of_mem _ hb⟩
  exact ⟨w,t,by rw [u]; exact p,by rw [u]; exact (contraction b z).trans q⟩

#print axioms products
#print axioms reach
end Dials
