module

public import Dar.FormMollify
public import Dar.Competitor
public import TauCeti.Analysis.Calculus.BumpFunction.Convolution

@[expose] public section

/-!
# Mollification at a point of differentiability

Subtract the affine tangent at the chosen point. The derivative of
the rescaled kernel has uniformly bounded first moment, so the
little-o estimate of the remainder yields convergence in operator
norm without any continuity assumption on the derivative.
-/

open Module Set Filter Topology MeasureTheory Metric ContinuousLinearMap
open scoped RealInnerProductSpace NNReal ContDiff Convolution

namespace Dar.Gibbs
open Competitor Forms.Kernel

section
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [HasContDiffBump V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  (μ : Measure V) [μ.IsAddHaarMeasure] (φ : ContDiffBump (0:V))

private theorem affine_deriv (L : V →L[ℝ] W) (a : W) (x : V) :
    fderiv ℝ (φ.normed μ ⋆[lsmul ℝ ℝ, μ] (fun y => L y + a)) x = L := by
  let b := ∫ t, φ.normed μ t • L t ∂μ
  have hb : Integrable (fun t => φ.normed μ t • L t) μ :=
    (φ.continuous_normed.smul L.continuous).integrable_of_hasCompactSupport
      φ.hasCompactSupport_normed.smul_right
  have he : φ.normed μ ⋆[lsmul ℝ ℝ, μ] (fun y => L y+a) = fun y => L y + a - b := by
    ext y
    rw [convolution_def]
    simp only [lsmul_apply,map_sub,sub_add_eq_add_sub]
    rw [integral_sub (φ.integrable_normed.smul_const _) hb,integral_smul_const,
      φ.integral_normed,one_smul]
  rw [he]
  exact ((L.hasFDerivAt.add_const _).sub_const _).fderiv

private noncomputable def dMoment : ℝ :=
  ∫ t, ‖t‖ * ‖fderiv ℝ (φ.normed μ) t‖ ∂μ

omit [FiniteDimensional ℝ V] [BorelSpace V] [μ.IsAddHaarMeasure] in
private theorem dMoment_nonneg : 0 ≤ dMoment μ φ :=
  integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)

private theorem dMoment_integrable :
    Integrable (fun t => ‖t‖ * ‖fderiv ℝ (φ.normed μ) t‖) μ := by
  have hc : ContDiff ℝ 1 (φ.normed μ) := φ.contDiff_normed
  exact (continuous_norm.mul (hc.continuous_fderiv one_ne_zero).norm).integrable_of_hasCompactSupport
    ((φ.hasCompactSupport_normed.fderiv ℝ).norm.mul_left)

variable {r δ : ℝ} {g : V → W} {x : V}

omit [CompleteSpace W] in
private theorem small_error (hr : 0 < r) (hg : Continuous g) (hd : 0 < δ)
    (h : ∀ t, ‖t‖ ≤ φ.rOut/r → ‖g (x-t)‖ ≤ δ*‖t‖) (v : V) :
    ‖fderiv ℝ (mollify μ φ hr g) x v‖ ≤ (δ*dMoment μ φ)*‖v‖ := by
  let ψ := rescale φ hr
  let q := fun t => ‖t‖ * ‖fderiv ℝ (φ.normed μ) t‖
  have hi : Integrable (fun t => (r ^ finrank ℝ V)*(δ*‖v‖) * q (r • t)) μ :=
    ((dMoment_integrable μ φ).comp_smul hr.ne').const_mul _
  unfold mollify
  rw [derivative_convolution μ ψ.contDiff_normed ψ.hasCompactSupport_normed
    hg.locallyIntegrable,convolution_def]
  refine (norm_integral_le_of_norm_le hi ?_).trans_eq ?_
  · apply ae_of_all
    intro t
    rw [lsmul_apply,norm_smul]
    by_cases ht : ‖t‖ ≤ φ.rOut/r
    · rw [normed_rescale μ φ hr,directional_dilate,Real.norm_eq_abs,abs_mul,
        abs_of_pos (pow_pos hr _),abs_mul,abs_of_pos hr]
      have hle : |directional (φ.normed μ) v (r • t)| ≤
          ‖fderiv ℝ (φ.normed μ) (r • t)‖ * ‖v‖ :=
        (fderiv ℝ (φ.normed μ) (r • t)).le_opNorm v
      refine (mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle hr.le)
        (pow_nonneg hr.le _)) (h t ht) (norm_nonneg _) (by positivity)).trans_eq ?_
      unfold q
      rw [norm_smul,Real.norm_of_nonneg hr.le]
      ring
    have hn : t ∉ tsupport (ψ.normed μ) := by
      rw [ψ.tsupport_normed_eq,mem_closedBall_zero_iff]
      exact ht
    rw [directional,fderiv_of_notMem_tsupport _ hn,_root_.zero_apply,norm_zero,zero_mul]
    unfold q
    positivity
  · rw [integral_const_mul,Measure.integral_comp_smul μ q r,abs_of_pos (by positivity),
      smul_eq_mul]
    change _ * (_ * dMoment μ φ) = _
    field_simp

private theorem mollify_deriv_le (hr : 0 < r) {f : V → W} (hf : Continuous f)
    (L : V →L[ℝ] W) (hd : 0 < δ)
    (h : ∀ t, ‖t‖ ≤ φ.rOut/r → ‖f (x-t)-f x-L ((x-t)-x)‖ ≤ δ*‖t‖) :
    ‖fderiv ℝ (mollify μ φ hr f) x - L‖ ≤ δ*dMoment μ φ := by
  let a := f x - L x
  let e := fun y => L y+a
  let g := fun y => f y-e y
  have he : Continuous e := L.continuous.add continuous_const
  have hg : Continuous g := hf.sub he
  have hs (t : V) (ht : ‖t‖ ≤ φ.rOut/r) : ‖g (x-t)‖ ≤ δ*‖t‖ := by
    convert h t ht using 2
    unfold g e a
    rw [map_sub L (x-t) x]
    abel
  let ψ := rescale φ hr
  have hc : mollify μ φ hr g = mollify μ φ hr f - mollify μ φ hr e := by
    funext y
    have hi (f' : V → W) (hf' : Continuous f') :=
      (ψ.hasCompactSupport_normed (μ := μ)).convolutionExists_left (μ := μ) (lsmul ℝ ℝ)
        ψ.continuous_normed hf'.locallyIntegrable y
    simp only [mollify,Pi.sub_apply,convolution_def,g,map_sub]
    exact integral_sub (hi f hf).integrable (hi e he).integrable
  have hsm (f' : V → W) (hf' : Continuous f') : ContDiff ℝ ∞ (mollify μ φ hr f') :=
    ψ.hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
      ψ.contDiff_normed hf'.locallyIntegrable
  apply opNorm_le_bound _ (mul_nonneg hd.le (dMoment_nonneg _ _))
  intro v
  have hb := small_error μ φ hr hg hd hs v
  rw [hc,fderiv_sub ((hsm f hf).differentiable (by simp) _) ((hsm e he).differentiable
    (by simp) _),show fderiv ℝ (mollify μ φ hr e) x = L from affine_deriv μ ψ L a x] at hb
  exact hb

end

theorem smooth_lip {n : ℕ} {Γ : E n → E n} {K : ℝ≥0} (h : LipschitzWith K Γ) :
    ∃ f : ℕ → E n → E n, (∀ i, ContDiff ℝ ∞ (f i)) ∧ (∀ i, LipschitzWith K (f i)) ∧
      TendstoUniformly f Γ atTop ∧ ∀ x, DifferentiableAt ℝ Γ x →
        Tendsto (fun i => fderiv ℝ (f i) x) atTop (𝓝 (fderiv ℝ Γ x)) := by
  let φ : ContDiffBump (0 : E n) := ⟨1,2,by norm_num,by norm_num⟩
  let r := fun i : ℕ => (i:ℝ) + 1
  have hr (i) : 0 < r i := by unfold r; positivity
  have ht : Tendsto r atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  let ψ := fun i => rescale φ (hr i)
  have hψ : Tendsto (fun i => (ψ i).rOut) atTop (𝓝 0) := tendsto_const_nhds.div_atTop ht
  refine ⟨fun i => mollify volume φ (hr i) Γ,fun i =>
    (ψ i).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
      (ψ i).contDiff_normed h.continuous.locallyIntegrable,
    fun i => h.normed_convolution (ψ i),
    ContDiffBump.tendstoUniformly_normed_convolution hψ h.uniformContinuous,?_⟩
  intro x hx
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hm := dMoment_nonneg volume φ
  let δ := ε / (dMoment volume φ + 1)
  have hd : 0 < δ := by unfold δ; positivity
  have hδ : δ*dMoment volume φ < ε := by
    have he := (div_mul_cancel₀ ε (by positivity : dMoment volume φ + 1 ≠ 0))
    change δ * _ = _ at he
    linarith
  obtain ⟨a,ha,ha'⟩ := Metric.mem_nhds_iff.mp (hx.hasFDerivAt.isLittleO.bound hd)
  filter_upwards [hψ.eventually (gt_mem_nhds ha)] with i hi
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (mollify_deriv_le volume φ (hr i) h.continuous _ hd ?_) hδ
  intro t ht'
  have he : x-t ∈ Metric.ball x a := by
    rw [mem_ball,dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg]
    exact ht'.trans_lt hi
  have hb := ha' he
  simpa only [mem_ofPred_eq,sub_right_comm x t x,sub_self,zero_sub,norm_neg] using hb

end Dar.Gibbs
