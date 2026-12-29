import Geometry.Adversary

namespace Twenty
open Finset Prices
variable (d : Design)

theorem advance {S G X J} (h : region S G X J) (p : G.Nonempty) (w : X.Nonempty)
    (q : Test) :
    ∃ a H Y K, H.Nonempty ∧ Y.Nonempty ∧
        region (part (table d true) S q a) H Y K ∧ power G X J ≤ 2*power H Y K := by
  rcases q with ((k|k)|(_|⟨j,g⟩))
  · obtain ⟨H,a,hs,hp,sz,ans⟩ := half_groups G p (fun i => i.val k)
    refine ⟨a,H,X,J,hp,w,?_,halve_power sz⟩
    exact fun i hi x hx t ht => mem_filter.mpr ⟨h i (hs hi) x hx t ht,ans i hi⟩
  · refine ⟨true,G,X,J.erase k,p,w,?_,turn_power le_rfl ?_⟩
    · intro i hi x hx t ht
      obtain ⟨u,v⟩ := valid_drop ht
      exact mem_filter.mpr ⟨h i hi x hx t u,v⟩
    · have := pred_card_le_card_erase (s:=J) (a:=k)
      omega
  · exact ⟨false,G,X,J,p,w,fun i hi x hx t ht => mem_filter.mpr ⟨h i hi x hx t ht,rfl⟩,
      turn_power le_rfl (by omega)⟩
  · by_cases v : (G.erase j).Nonempty
    · refine ⟨false,G.erase j,X,J,v,w,?_,halve_power ?_⟩
      · intro i hi x hx t ht
        obtain ⟨e,ig⟩ := mem_erase.mp hi
        exact mem_filter.mpr ⟨h i ig x hx t ht,by rw [on_region d i j x t ht]; simp [e]⟩
      · have := pred_card_le_card_erase (s:=G) (a:=j)
        have := card_pos.mpr v
        omega
    · obtain ⟨c,e,use⟩ := exceptional g
      obtain ⟨Y,a,ys,yp,sz,ans⟩ := thin_subset X w c e
      refine ⟨a,G,Y,J,p,yp,?_,turn_power le_rfl (by omega)⟩
      intro i hi x hx t ht
      have same : i=j := by by_contra n; exact v ⟨i,mem_erase.mpr ⟨n,hi⟩⟩
      refine mem_filter.mpr ⟨h i hi x (ys hx) t ht,?_⟩
      rw [on_region d i j x t ht,use,ans x hx]
      simp [same]

theorem survive {S k} (t : Tree (table d true) S k)
    {G X J} (h : region S G X J) (p : G.Nonempty) (w : X.Nonempty) :
    power G X J ≤ 2^(k+1) := by
  induction t generalizing G X J with
  | @leaf S k tiny =>
    have v : 2^1 ≤ (2:ℕ)^(k+1) := Nat.pow_le_pow_right (by decide) (by omega)
    exact (leaf_power h p w tiny).trans v
  | @step S k q _ ih =>
    obtain ⟨a,H,Y,K,hp,yp,go,sz⟩ := advance d h p w q
    rw [pow_succ' 2 (k+1)]
    exact sz.trans (Nat.mul_le_mul_left 2 (ih a go hp yp))

private theorem more_bits {a n k b : ℕ} (h : a*2^n ≤ 2^(k+1))
    (lo : 2^b < a) : b+n ≤ k := by
  have lt : 2^(b+n) < (2:ℕ)^(k+1) := by
    rw [pow_add]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right lo (by positivity)) h
  exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp lt)

private theorem large {k : ℕ} {S : Finset W} (t : Tree (table d true) S k)
    (r : region S univ univ univ) : 520 ≤ k := by
  have p : (univ : Finset Chan).Nonempty := ⟨point 0,mem_univ _⟩
  have w : (univ : Finset Lab).Nonempty := ⟨point 0,mem_univ _⟩
  have h := survive d t r p w
  simp only [power,card_univ,csize,lsize,Fintype.card_fin] at h
  exact more_bits h (by decide : 2^5 < 63)

theorem difficult_min {k : ℕ} (t : Tree (table d true) univ k) : 520 ≤ k := by
  apply large d t
  simp only [region,mem_univ,implies_true]

#print axioms survive
#print axioms difficult_min
end Twenty
