module

public import Dar.PositionMoment

@[expose] public section

/-!
# Positive parts of affine tests

The support of the test can be chosen to contain the two translated
bodies. On the sum and on the intersection only a lower bound is
needed. Balance removes the offset due to the ball in the enlarged sum.
-/

open MeasureTheory Set Metric ConvexBody Filter Topology
open scoped RealInnerProductSpace Pointwise

namespace Dar.Boundary
open Competitor Perturbed

variable {n : ℕ} {K L C : ConvexBody (E n)}

noncomputable def positivePart (x d : E n) (M : ℝ) (z : U n × E n) :=
  max (M + ⟪d,x+z.2⟫) 0

theorem positive_test (x d : E n) (M : ℝ) : Test (positivePart x d M) := by
  refine ⟨by unfold positivePart; fun_prop,fun z => le_max_right _ _,fun u => ⟨convex_univ,?_⟩⟩
  intro y _ z _ a b ha hb hab
  simp only [positivePart,smul_eq_mul,inner_add_right,real_inner_smul_right]
  apply max_le
  · have h₁ := mul_le_mul_of_nonneg_left (le_max_left (M + (⟪d,x⟫ + ⟪d,y⟫)) 0) ha
    have h₂ := mul_le_mul_of_nonneg_left (le_max_left (M + (⟪d,x⟫ + ⟪d,z⟫)) 0) hb
    linear_combination h₁ + h₂ - (M + ⟪d,x⟫) * hab
  · exact add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _))

theorem positive_sum (x d : E n) (M : ℝ) (u : U n) (y z : E n) :
    positivePart (x+x) d (2*M) (u,y+z) ≤
      positivePart x d M (u,y) + positivePart x d M (u,z) := by
  simp only [positivePart,inner_add_right]
  apply max_le
  · linarith only [le_max_left (M + (⟪d,x⟫ + ⟪d,y⟫)) 0,le_max_left (M + (⟪d,x⟫ + ⟪d,z⟫)) 0]
  · exact add_nonneg (le_max_right _ _) (le_max_right _ _)

variable [NeZero n]

theorem integral_positive_part (hn : 2 ≤ n) (hi : (interior (K : Set (E n))).Nonempty)
    {x d : E n} {M : ℝ} (hp : ∀ y ∈ x +ᵥ K, 0 ≤ M + ⟪d,y⟫) :
    (∫ z, positivePart x d M z ∂joint K) = moment (x +ᵥ K) d M := by
  rw [← moment_joint hn hi]
  apply integral_congr_ae
  filter_upwards [joint_mem hn hi] with z hz
  apply max_eq_left
  apply hp
  rw [← SetLike.mem_coe,coe_vadd]
  exact ⟨_,hz,rfl⟩

theorem positive_offset (hn : 2 ≤ n) (hi : (interior (K : Set (E n))).Nonempty)
    (x d : E n) (M s : ℝ) :
    moment (x +ᵥ K) d M ≤
      ∫ z, positivePart x d M (z.1,z.2 - s • z.1.val) ∂joint K := by
  have hh : (∫ z, ⟪d,z.1.val⟫ ∂joint K) = 0 := by
    have h := integral_inner_areaMeasure_eq_zero (n-1) K d
    rw [← joint_fst hn hi,integral_map measurable_fst.aemeasurable
      (show Continuous (fun z : U n => ⟪d,z.val⟫) by fun_prop).aestronglyMeasurable] at h
    exact h
  have ha : Integrable (fun z : U n × E n => M + ⟪d,x+z.2⟫) (joint K) :=
    integrable_joint hn hi le_rfl (by fun_prop)
  have hb : Integrable (fun z : U n × E n => s*⟪d,z.1.val⟫) (joint K) :=
    integrable_joint hn hi le_rfl (by fun_prop)
  rw [← moment_joint hn hi]
  calc
    _ = ∫ z, (M + ⟪d,x+z.2⟫) - s*⟪d,z.1.val⟫ ∂joint K := by
      rw [integral_sub ha hb,integral_const_mul,hh,mul_zero,sub_zero]
    _ ≤ _ := by
      apply integral_mono (ha.sub hb) (integrable_joint hn hi le_rfl
        (by unfold positivePart; fun_prop))
      intro z
      simp only [Pi.sub_apply,positivePart,← add_sub_assoc,inner_sub_right,real_inner_smul_right]
      exact le_max_left _ _

theorem positive_cost (hn : 2 ≤ n) (hi : (interior (C : Set (E n))).Nonempty)
    {ρ ξ : Measure (U n × E n)} (hj : joint C = ρ + ξ) (x d : E n) (M : ℝ) :
    moment (x +ᵥ C) d M ≤ cost ρ ξ (positivePart x d M) (positivePart x d M) 0 := by
  have hf := integrable_joint hn hi le_rfl (positive_test x d M).cont
  have h := positive_offset hn hi x d M 0
  simp only [zero_smul,sub_zero,Prod.mk.eta] at h
  rw [hj,integral_add_measure (hf.mono_measure ((Measure.le_add_right le_rfl).trans_eq hj.symm))
    (hf.mono_measure ((Measure.le_add_left le_rfl).trans_eq hj.symm))] at h
  simpa only [cost,Prod.fst_zero,Prod.snd_zero,add_zero,Prod.mk.eta] using h

end Dar.Boundary
