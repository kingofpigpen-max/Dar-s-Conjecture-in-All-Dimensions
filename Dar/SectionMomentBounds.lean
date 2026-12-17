module

public import Dar.SectionEntries

/-!
# Uniform integral bounds for the localized Hessian

Each localized second derivative integrates to zero. Thus the diagonal
terms on the right of the pointwise bounds disappear on integration.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped RealInnerProductSpace Pointwise NNReal ENNReal ContDiff

namespace Dar.Sections

open MixedDerivative

variable {X ι : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] {D : Set X} {f : X → ℝ} {G : X → X} {E : Submodule ℝ X}
  {l : Filter ι} {h : ι → ℝ} {L : ι → X ≃L[ℝ] X} {α C : ℝ}

variable [MeasurableSpace X] [BorelSpace X]

namespace Cutoff

variable {χ : ContDiffBump (0:X)} {v w : X}

theorem norm_region (hu : Localized ((χ : X → ℝ) * f)) (v w : X) (p : ℝ≥0∞) :
    eLpNorm (partial₂ ((χ : X → ℝ) * f) v w) p (volume.restrict (region χ)) =
      eLpNorm (partial₂ ((χ : X → ℝ) * f) v w) p volume := by
  apply eLpNorm_restrict_eq_of_support_subset (hu.mem v w p).aestronglyMeasurable
  intro x hx
  exact mem_closedBall.mpr (le_of_not_gt (fun h => hx (outside χ f h v w)))

theorem mean_region (hu : Localized ((χ : X → ℝ) * f)) (v w : X) :
    ∫ x in region χ, partial₂ ((χ : X → ℝ) * f) v w x = 0 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero,partial_mean hu]
  intro x hx
  exact outside χ _ (lt_of_not_ge (mt mem_closedBall.mpr hx)) _ _

theorem first_bound {M : ℝ} {i : ι}
    (hu : Localized ((χ : X → ℝ) * potential f h L i))
    (hb : ∀ᵐ x ∂volume.restrict (region χ), Bounds χ E f G h L i M x)
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    eLpNorm (partial₂ ((χ : X → ℝ) * potential f h L i) v w) 1 volume ≤
      ENNReal.ofReal (volume.real (region χ) * (3*M)) := by
  let : IsFiniteMeasure (volume.restrict (region χ)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (compact χ).measure_lt_top⟩
  have hi (a b : X) := ((hu.mem a b 1).restrict (region χ)).integrable le_rfl
  rw [← norm_region hu,eLpNorm_one_eq_lintegral_eNorm (hi v w).aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm (hi v w)]
  apply ENNReal.ofReal_le_ofReal
  have hi' := (hi v v).add (hi w w)
  apply (integral_mono_ae (hi v w).norm (hi'.add (integrable_const (3*M)))
    (hb.mono fun _ q => q.first hv hw)).trans
  rw [integral_add' hi' (integrable_const _),integral_add' (hi v v) (hi w w),
    mean_region hu,mean_region hu,setIntegral_const]
  simp

omit [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [BorelSpace X] in
theorem norm_two {μ : Measure X} (hf : MemLp f 2 μ) :
    eLpNorm f 2 μ = (ENNReal.ofReal (∫ x, f x ^ 2 ∂μ)) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable,
    ENNReal.toReal_ofNat,ofReal_integral_eq_lintegral_ofReal hf.integrable_sq
      (Eventually.of_forall fun x => sq_nonneg _)]
  simp_rw [ENNReal.rpow_two,Real.eNorm_eq_ofReal_abs,← ENNReal.ofReal_pow (abs_nonneg _),sq_abs]

theorem second_bound {M : ℝ} {i : ι}
    (hu : Localized ((χ : X → ℝ) * potential f h L i))
    (hb : ∀ᵐ x ∂volume.restrict (region χ), Bounds χ E f G h L i M x)
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (he : v ∈ E) :
    eLpNorm (partial₂ ((χ : X → ℝ) * potential f h L i) v w) 2 volume ≤
      (ENNReal.ofReal (volume.real (region χ) * (4*M^2))) ^ (1 / 2 : ℝ) := by
  let : IsFiniteMeasure (volume.restrict (region χ)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (compact χ).measure_lt_top⟩
  have hi := (hu.mem v w 2).restrict (region χ)
  have hi' := (((hu.mem w w 1).restrict (region χ)).integrable le_rfl).const_mul (2*M)
  rw [← norm_region hu,norm_two hi]
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  apply ENNReal.ofReal_le_ofReal
  apply (integral_mono_ae hi.integrable_sq (hi'.add (integrable_const (4*M^2)))
    (hb.mono fun _ q => q.second hv hw he)).trans
  rw [integral_add' hi' (integrable_const _),integral_const_mul,
    mean_region hu,setIntegral_const]
  simp

end Cutoff

theorem Scale.moments (s : Scale l E D f G h L α C)
    (χ : ContDiffBump (0:X)) (hr : χ.rOut < α/8) :
    ∃ A B : ℝ≥0∞, A ≠ ⊤ ∧ B ≠ ⊤ ∧ ∀ᶠ i in l,
      let F := (χ : X → ℝ) * potential f h L i
      Localized F ∧ ∀ v w : X, ‖v‖ = 1 → ‖w‖ = 1 →
        eLpNorm (partial₂ F v w) 1 volume ≤ A ∧
        (v ∈ E → eLpNorm (partial₂ F v w) 2 volume ≤ B) := by
  obtain ⟨M,_,hm⟩ := s.bounds χ hr
  refine ⟨ENNReal.ofReal (volume.real (Cutoff.region χ) * (3*M)),
    (ENNReal.ofReal (volume.real (Cutoff.region χ) * (4*M^2))) ^ (1 / 2 : ℝ),
    ENNReal.ofReal_ne_top,ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top,?_⟩
  filter_upwards [hm] with i hi
  exact ⟨hi.1,fun _ _ hv hw => ⟨Cutoff.first_bound hi.1 hi.2 hv hw,
    Cutoff.second_bound hi.1 hi.2 hv hw⟩⟩

end Dar.Sections
