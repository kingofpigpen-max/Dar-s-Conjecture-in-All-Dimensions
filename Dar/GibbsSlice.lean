module

public import Dar.GibbsAngular

@[expose] public section

/-!
# Averages at a fixed radius

The pullbacks at a fixed radius are bounded on the sphere for each
fixed smoothing parameter. No uniform estimate is needed in order to
separate the radial integration from the transverse averaging.
-/

open Set MeasureTheory Filter Module TauCeti exteriorPower
open scoped RealInnerProductSpace

namespace Dar.Gibbs
open Competitor Boundary

noncomputable section

variable {n k : ℕ} {F : E n → ℝ} {h : ℝ} {J : Set (E n)}
  {α : E n → Form n k} {g : E n → ℝ}

def sliceVector (F : E n → ℝ) (h : ℝ) (α : E n → Form n k) (u : U n) (t : ℝ) : Blade n k :=
  ∫ z in noiseBall n, ζ n z • candidate F h α (t,z) u

namespace Potential

variable [NeZero n] (H : Potential F) (hh : 0 < h)
include H hh

theorem candidate_measurable (ha : Measurable α) :
    Measurable (fun p : (ℝ × E n) × U n => candidate F h α p.1 p.2) :=
  measurable_pullVector (ha.comp (H.radiusMap_continuous hh).measurable)
    (H.radiusMap_fderiv hh).measurable

theorem average_measurable (ha : Measurable α) : Measurable (average F h α) := by
  have hm : Measurable (Function.uncurry (fun (u : U n) p => candidate F h α p u)) :=
    (H.candidate_measurable hh ha).comp (f:=fun p : (U n) × ℝ × E n => (p.2,p.1)) measurable_swap
  exact hm.stronglyMeasurable.integral_prod_right.measurable

theorem candidate_bound (ha : ∃ C : ℝ, ∀ x, ‖α x‖ ≤ C) :
    ∃ D : ℝ, ∀ p ∈ Icc (1:ℝ) 2 ×ˢ noiseBall n, ∀ u, ‖candidate F h α p u‖ ≤ D := by
  obtain ⟨C,hC⟩ := ha
  obtain ⟨L,hL⟩ := (((isCompact_Icc (a:=(1:ℝ)) (b:=2)).prod (noiseBall_compact n)).prod
    (isCompact_univ (X := U n))).exists_bound_of_continuousOn (H.radiusMap_fderiv hh).continuousOn
  refine ⟨‖(alternatingFormEquiv (E n) k).symm.toLinearMap.toContinuousLinearMap‖ *
    (C * L^k),fun p hp u => ?_⟩
  have he := hL (p,u) ⟨hp,mem_univ u⟩
  exact (pullVector_bound _ _).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (hC _) (pow_le_pow_left₀ (norm_nonneg _) he _)
      (by positivity) ((norm_nonneg _).trans (hC 0))) (norm_nonneg (alternatingFormEquiv (E n) k).symm.toLinearMap.toContinuousLinearMap))

theorem average_bound (ha : ∃ C : ℝ, ∀ x, ‖α x‖ ≤ C) :
    ∃ D : ℝ, ∀ u, ‖average F h α u‖ ≤ D := by
  obtain ⟨D,hD⟩ := H.candidate_bound hh ha
  refine ⟨D,fun u => ?_⟩
  simpa [average] using (norm_integral_le_of_norm_le (integrable_const (μ:=noiseMeasure n) D)
    (f := fun p => candidate F h α p u) ((ae_noise n).mono fun p hp => hD p hp u))

theorem ambient_bound (ha : ∃ C : ℝ, ∀ x, ‖α x‖ ≤ C) (hj : IsCompact J) :
    ∃ D : ℝ, ∀ y ∈ J, ‖ambient F h α y‖ ≤ D := by
  obtain ⟨D,hD⟩ := H.contribution_bound hh ha hj
  refine ⟨∫ _ : E n in noiseBall n, D,fun y hy => ?_⟩
  exact norm_integral_le_of_norm_le
    (integrableOn_const (noiseBall_compact n).measure_lt_top.ne)
    ((noiseBall_ae n).mono fun z hz => hD y hy z hz)

theorem candidate_integrable (ha : Controlled F α g) (u : U n) :
    IntegrableOn (fun p => candidate F h α p u) (Icc (1:ℝ) 2 ×ˢ noiseBall n)
      (volume.prod volume) := by
  obtain ⟨D,hD⟩ := H.candidate_bound hh ha.bounded
  have hm := (H.candidate_measurable hh ha.measurable).comp
    (measurable_id.prodMk (measurable_const (a:=u)))
  have hc := (isCompact_Icc (a:=(1:ℝ)) (b:=2)).prod (noiseBall_compact n)
  exact (integrableOn_const hc.measure_lt_top.ne (C:=D)).mono' hm.aestronglyMeasurable
    ((ae_restrict_mem hc.measurableSet).mono fun p hp => hD p hp u)

theorem average_eq (ha : Controlled F α g) (u : U n) :
    average F h α u = ∫ t in Icc (1:ℝ) 2, sliceVector F h α u t :=
  noise_integral' (H.candidate_integrable hh ha u)

theorem slice_integrable (ha : Controlled F α g) (u : U n) :
    IntegrableOn (sliceVector F h α u) (Icc (1:ℝ) 2) := by
  have hi := (H.candidate_integrable hh ha u).continuousOn_smul
    ((ζ_continuous n).comp continuous_snd).continuousOn (isCompact_Icc.prod (noiseBall_compact n))
  unfold IntegrableOn at hi
  rw [← Measure.prod_restrict] at hi
  exact hi.integral_prod_left

theorem slice_apply' (ha : Controlled F α g) (u : U n) {t : ℝ} (ht : t ∈ Icc (1:ℝ) 2)
    (v : Blade n k) :
    ⟪sliceVector F h α u t,v⟫ =
      ∫ z in noiseBall n, ζ n z * ⟪candidate F h α (t,z) u,v⟫ := by
  obtain ⟨D,hD⟩ := H.candidate_bound hh ha.bounded
  have hm : Measurable (fun z => candidate F h α (t,z) u) :=
    (H.candidate_measurable hh ha.measurable).comp (f:=fun z : E n => ((t,z),u))
      ((measurable_const.prodMk measurable_id).prodMk measurable_const)
  have hi : IntegrableOn (fun z => candidate F h α (t,z) u) (noiseBall n) :=
    (integrableOn_const (noiseBall_compact n).measure_lt_top.ne (C:=D)).mono'
      hm.aestronglyMeasurable ((noiseBall_ae n).mono fun z hz => hD (t,z) ⟨ht,hz⟩ u)
  have hj : IntegrableOn (fun z => ζ n z • candidate F h α (t,z) u) (noiseBall n) :=
    hi.continuousOn_smul (ζ_continuous n).continuousOn (noiseBall_compact n)
  rw [sliceVector,vector_integral_inner hj]
  exact integral_congr_ae (ae_of_all _ fun _ => real_inner_smul_left ..)

theorem candidate_eval (α : E n → Form n k) (u : U n) (t : ℝ) (z : E n)
    (w : Fin k → E n) :
    ⟪candidate F h α (t,z) u,ιMulti ℝ k w⟫ = α (T F h z (t • u.val))
        (fun i => t • fderiv ℝ (T F h z) (t • u.val) (angular u (w i))) := by
  rw [candidate_apply]
  apply congrArg (α (T F h z (t • u.val)))
  funext i
  exact H.radiusMap_deriv hh (t,z) u (w i)

theorem slice_apply (ha : Controlled F α g) (u : U n) {t : ℝ} (ht : t ∈ Icc (1:ℝ) 2)
    (w : Fin k → E n) :
    ⟪sliceVector F h α u t,ιMulti ℝ k w⟫ =
      ∫ z in noiseBall n, ζ n z * α (T F h z (t • u.val))
        (fun i => t • fderiv ℝ (T F h z) (t • u.val) (angular u (w i))) := by
  rw [H.slice_apply' hh ha u ht]
  apply integral_congr_ae
  exact ae_of_all _ fun z => congrArg (fun c => ζ n z * c) (H.candidate_eval hh α u t z w)

end Potential
end
end Dar.Gibbs
