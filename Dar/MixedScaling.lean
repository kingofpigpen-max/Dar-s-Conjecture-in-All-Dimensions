module

public import Dar.MixedBlocks

@[expose] public section

/-!
# Anisotropic changes of scale

The product of the two directional factors is removed from the
function. The mixed derivative is then unchanged up to composition,
whereas the pure derivatives acquire reciprocal factors.
-/

open MeasureTheory Set Filter Topology TauCeti SchwartzMap LineDeriv
open scoped ENNReal NNReal SchwartzMap LineDeriv Laplacian

namespace Dar.MixedDerivative

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ι J : Type*} [Fintype J] {L : Filter ι}

def rescale (a b : ℝ) (D : E ≃L[ℝ] E) (u : 𝓢(E, ℂ)) : 𝓢(E, ℂ) :=
  (a*b)⁻¹ • compCLMOfContinuousLinearEquiv ℝ D u

variable {a b d e : ℝ} {D : E ≃L[ℝ] E} {v w : E}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem rescale_derivative (a b : ℝ) (hv : D v = d • v) (hw : D w = e • w)
    (u : 𝓢(E, ℂ)) :
    ∂_{v} (∂_{w} (rescale a b D u)) =
      ((a*b)⁻¹*(d*e)) • compCLMOfContinuousLinearEquiv ℝ D (∂_{v} (∂_{w} u)) := by
  simp only [rescale,lineDerivOp_smul,lineDerivOp_compCLMOfContinuousLinearEquiv,hv,hw,
    lineDerivOp_left_smul,map_smul,smul_smul]
  rw [mul_comm d e,mul_assoc]

theorem rescale_norm (ha : 0 < a) (hb : 0 < b) (hD : MeasurePreserving D volume volume)
    (hv : D v = a • v) (hw : D w = b • w) (u : 𝓢(E, ℂ)) (p : ℝ≥0∞) :
    eLpNorm (entry v w (rescale a b D u)) p volume = eLpNorm (entry v w u) p volume := by
  unfold entry
  rw [eLpNorm_congr_ae (SchwartzMap.coeFn_toLp _ _ _),
    eLpNorm_congr_ae (SchwartzMap.coeFn_toLp _ _ _),rescale_derivative a b hv hw,
    inv_mul_cancel₀ (mul_pos ha hb).ne',one_smul,compCLMOfContinuousLinearEquiv_apply]
  exact eLpNorm_comp_measurePreserving (SchwartzMap.continuous _).aestronglyMeasurable hD

theorem rescale_integral (a b : ℝ) (hD : MeasurePreserving D volume volume)
    (hv : D v = d • v) (hw : D w = e • w) (u : 𝓢(E, ℂ)) :
    (∫⁻ x, ‖entry v w (rescale a b D u) x‖ₑ) =
      ‖(a*b)⁻¹*(d*e)‖ₑ * ∫⁻ x, ‖entry v w u x‖ₑ := by
  let f := ∂_{v} (∂_{w} u)
  have he (z : 𝓢(E, ℂ)) : (∫⁻ x, ‖z.toLp 2 volume x‖ₑ) = ∫⁻ x, ‖z x‖ₑ :=
    lintegral_congr_ae ((z.coeFn_toLp 2 volume).mono fun x hx => congrArg _ hx)
  unfold entry
  rw [he,he,rescale_derivative a b hv hw]
  simp only [smul_apply,compCLMOfContinuousLinearEquiv_apply,Function.comp_apply,
    eNorm_smul]
  refine (lintegral_const_mul _ (f.continuous.comp D.continuous).measurable.eNorm).trans ?_
  exact congrArg (_ * ·) (hD.lintegral_comp f.continuous.measurable.eNorm)

theorem adjust {u : ι → 𝓢(E, ℂ)} {a b : ι → ℝ} {D : ι → E ≃L[ℝ] E}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hD : ∀ i, MeasurePreserving (D i) volume volume)
    (hv : ∀ i, D i v = a i • v) (hw : ∀ i, D i w = a i • w)
    (hl : Tendsto (fun i => ENNReal.ofReal (a i / b i) * ∫⁻ x, ‖entry v w (u i) x‖ₑ) L (𝓝 0)) :
    Tendsto (fun i => ∫⁻ x, ‖entry v w (rescale (a i) (b i) (D i) (u i)) x‖ₑ) L (𝓝 0) := by
  apply hl.congr
  intro i
  rw [rescale_integral _ _ (hD i) (hv i) (hw i)]
  have h : (a i * b i)⁻¹ * (a i * a i) = a i / b i := by
    have h₁ := (ha i).ne'
    have h₂ := (hb i).ne'
    field_simp
  rw [h,Real.eNorm_of_nonneg (div_pos (ha i) (hb i)).le]

theorem scaled_blocks [Nontrivial E] (B : OrthonormalBasis J ℝ E) (v w : E)
    (u : ι → 𝓢(E, ℂ)) {M : ℝ} (hu : ∀ i, ‖entry v w (u i)‖ ≤ M)
    {a b : ι → ℝ} {D : ι → E ≃L[ℝ] E}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hD : ∀ i, MeasurePreserving (D i) volume volume)
    (hv : ∀ i, D i v = a i • v) (hw : ∀ i, D i w = b i • w)
    (h : ∀ j, ((∀ i, D i (B j) = a i • B j) ∧
        Tendsto (fun i => ENNReal.ofReal (a i / b i) *
          ∫⁻ x, ‖entry (B j) v (u i) x‖ₑ) L (𝓝 0)) ∨
      ((∀ i, D i (B j) = b i • B j) ∧
        Tendsto (fun i => ENNReal.ofReal (b i / a i) *
          ∫⁻ x, ‖entry (B j) w (u i) x‖ₑ) L (𝓝 0))) :
    Tendsto (fun i => eLpNorm (entry v w (u i)) (3/2) volume) L (𝓝 0) := by
  let U := fun i => rescale (a i) (b i) (D i) (u i)
  have he (i : ι) (p : ℝ≥0∞) :
      eLpNorm (entry v w (U i)) p volume = eLpNorm (entry v w (u i)) p volume :=
    rescale_norm (ha i) (hb i) (hD i) (hv i) (hw i) (u i) p
  have hm (i : ι) : ‖entry v w (U i)‖ ≤ M := by
    rw [Lp.norm_def,he,← Lp.norm_def]
    exact hu i
  simp_rw [← he]
  apply blocks B v w U hm
  intro j
  rcases h j with ⟨hj,hj'⟩|⟨hj,hj'⟩
  · exact Or.inl (adjust ha hb hD hj hv hj')
  · right
    have he' : U = fun i => rescale (b i) (a i) (D i) (u i) := by
      funext i
      simp [U,rescale,mul_comm]
    rw [he']
    exact adjust hb ha hD hj hw hj'

end

end Dar.MixedDerivative
