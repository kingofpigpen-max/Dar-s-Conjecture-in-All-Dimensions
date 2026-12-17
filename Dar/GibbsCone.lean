module

public import Dar.GibbsNeighborhood

@[expose] public section

/-!
# Uniform perturbation of the normal homotopy

The initial endpoint is the gradient divided by the radial parameter.
No choice of an inverse for the gradient is involved.
-/

open Set ConvexBody TopologicalSpace Module MeasureTheory TauCeti Filter Metric exteriorPower
open scoped RealInnerProductSpace Pointwise NNReal Manifold Topology

namespace Dar.Boundary.Smoothing
open Competitor Vanishing Gibbs

noncomputable section

variable {n k : ℕ} [NeZero n] {K Y : ConvexBody (E n)} {x : E n}
  {r s t : ℝ} {Γ v : E n → E n} {M : ℝ≥0}
variable {J : Set (U n)} {A D : Opens (U n)} {W : Set (E n)}

theorem stable_segments {P : E n → E n} (hW : IsCompact W)
    (hP : Continuous P) (hΓ : Continuous Γ)
    (h : ∀ y ∈ W, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 0 < a+b →
      a • P y+b • Γ y ∈ radialCone A) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ W, ∀ t ∈ Icc (1:ℝ) 2, ∀ u w : E n,
      dist (P y) (t • u) < ε → dist w (Γ y) < ε →
      ∀ s ∈ Icc (0:ℝ) 1, (1-s) • u+s • w ∈ radialCone A := by
  let : Fact (finrank ℝ (E n) = n-1+1) :=
    ⟨by rw [finrank_euclideanSpace,Fintype.card_fin,Nat.sub_add_cancel (NeZero.pos n)]⟩
  let L := W ×ˢ Icc (1:ℝ) 2 ×ˢ Icc (0:ℝ) 1
  let f (p : E n × ℝ × ℝ) :=
    (1-p.2.2) • (p.2.1⁻¹ • P p.1)+p.2.2 • Γ p.1
  have hL : IsCompact L := hW.prod (isCompact_Icc.prod isCompact_Icc)
  have hn (p : E n × ℝ × ℝ) (hp : p ∈ L) : p.2.1 ≠ 0 := (zero_lt_one.trans_le hp.2.1.1).ne'
  have hf : ContinuousOn f L := by
    have h₁ : ContinuousOn (fun p : E n × ℝ × ℝ => p.2.1⁻¹) L :=
      (continuous_fst.comp continuous_snd).continuousOn.inv₀ hn
    exact (continuousOn_const.sub (continuous_snd.comp continuous_snd).continuousOn |>.smul
      (h₁.smul (hP.comp continuous_fst).continuousOn)).add
        ((continuous_snd.comp continuous_snd).continuousOn.smul (hΓ.comp continuous_fst).continuousOn)
  have hm : f '' L ⊆ radialCone A := by
    rintro _ ⟨⟨y,t,s⟩,⟨hy,ht,hs⟩,rfl⟩
    change s ∈ Icc (0:ℝ) 1 at hs
    have ht' : 0 < t := zero_lt_one.trans_le ht.1
    change (1-s) • (t⁻¹ • P y)+s • Γ y ∈ _
    rw [smul_smul]
    have h₁ : 0 ≤ (1-s)*t⁻¹ := mul_nonneg (sub_nonneg.mpr hs.2) (by positivity)
    apply h y hy _ _ h₁ hs.1
    rcases hs.1.eq_or_lt with he|he
    · rw [← he,add_zero,sub_zero,one_mul]
      positivity
    exact add_pos_of_nonneg_of_pos h₁ he
  obtain ⟨δ,hδ,hb⟩ := (hL.image_of_continuousOn hf).exists_cthickening_subset_open
    (radialCone_open (m:=n-1) A) hm
  refine ⟨δ/2,by positivity,?_⟩
  intro y hy t ht u w hp hw s hs
  have ht' := zero_lt_one.trans_le ht.1
  have hd : dist u (t⁻¹ • P y) < δ/2 := by
    have he := hp
    rw [dist_comm] at he
    have hr : dist (t⁻¹ • (t • u)) (t⁻¹ • P y) < δ/2 := by
      rw [dist_smul₀,Real.norm_of_nonneg (by positivity)]
      exact (mul_le_of_le_one_left dist_nonneg (inv_le_one_of_one_le₀ ht.1)).trans_lt he
    rwa [inv_smul_smul₀ ht'.ne'] at hr
  apply hb
  apply thickening_subset_cthickening
  refine mem_thickening_iff.mpr ⟨_,⟨(y,t,s),⟨hy,ht,hs⟩,rfl⟩,?_⟩
  change dist ((1-s) • u+s • w) ((1-s) • (t⁻¹ • P y)+s • Γ y) < δ
  refine (_root_.dist_add_add_le _ _ _ _).trans_lt ?_
  rw [dist_smul₀,dist_smul₀,Real.norm_of_nonneg (sub_nonneg.mpr hs.2),Real.norm_of_nonneg hs.1]
  have h₁ := (mul_le_of_le_one_left dist_nonneg (sub_le_self (1:ℝ) hs.1)).trans_lt hd
  have h₂ := (mul_le_of_le_one_left dist_nonneg hs.2).trans_lt hw
  exact (add_lt_add h₁ h₂).trans_eq (add_halves _)

end
end Dar.Boundary.Smoothing
