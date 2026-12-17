module

public import Dar.ParallelField

@[expose] public section

/-!
# Limit of the curvature measure on a contact sector

After transport to the boundary of L, both shape operators stay in a
fixed compact ball. Their exterior powers converge pointwise almost
everywhere, and bounded convergence applies to all bounded measurable
weights on the normal sphere.
-/

open Set ConvexBody Filter Topology MeasureTheory
open scoped RealInnerProductSpace Pointwise NNReal
namespace Dar.Boundary
open Competitor

variable {n k : ℕ} {K L C Y : ConvexBody (E n)} {s t : ℝ}
  {x : E n} {u : U n}

private noncomputable def weight (v : Blade n k) (p : (E n →L[ℝ] E n) × (E n →L[ℝ] E n)) : ℝ :=
  |(ContinuousLinearMap.id ℝ (E n)+p.1).det| * ⟪exteriorPower.map k p.2.toLinearMap v,v⟫

private theorem continuous_weight (v : Blade n k) : Continuous (weight v) := by
  have hd : Continuous (fun p : (E n →L[ℝ] E n) × (E n →L[ℝ] E n) =>
      (ContinuousLinearMap.id ℝ (E n)+p.1).det) :=
    ContinuousLinearMap.continuous_det.comp (continuous_const.add continuous_fst)
  have he : Continuous (fun A : CurvatureOp n k => ⟪A v,v⟫) := by fun_prop
  exact hd.abs.mul (he.comp ((continuous_exteriorPower k).comp continuous_snd))

private theorem field_continuous (v : U n → Blade n k) (hv : Continuous v) :
    Continuous (fun z : U n × (E n →L[ℝ] E n) × (E n →L[ℝ] E n) =>
      weight (v z.1) z.2) := by
  have hd : Continuous (fun z : U n × (E n →L[ℝ] E n) × (E n →L[ℝ] E n) =>
      (ContinuousLinearMap.id ℝ (E n)+z.2.1).det) :=
    ContinuousLinearMap.continuous_det.comp (continuous_const.add continuous_snd.fst)
  exact hd.abs.mul ((((continuous_exteriorPower (V:=E n) k).comp continuous_snd.snd).clm_apply
    (hv.comp continuous_fst)).inner (hv.comp continuous_fst))

private theorem weight_bound (v : U n → Blade n k) (hv : Continuous v) (s : ℝ) :
    ∃ b : ℝ, ∀ u : U n, ∀ A B : E n →L[ℝ] E n, ‖A‖ ≤ s⁻¹ → ‖B‖ ≤ s⁻¹ →
      ‖weight (v u) (A,B)‖ ≤ b := by
  have hc := isCompact_closedBall (0 : E n →L[ℝ] E n) s⁻¹
  obtain ⟨b,hb⟩ := (isCompact_univ.prod (hc.prod hc)).exists_bound_of_continuousOn
    (field_continuous v hv).continuousOn
  exact ⟨b,fun u A B ha hb' => hb (u,A,B) ⟨mem_univ _,by
    rwa [Metric.mem_closedBall,dist_zero_right],by rwa [Metric.mem_closedBall,dist_zero_right]⟩⟩

private noncomputable def flow (Y : ConvexBody (E n)) (t : ℝ) (z : U n × E n) :=
  (t • shape Y z.2,shape Y (z.2+t • z.1.val))

private theorem measurable_flow (Y : ConvexBody (E n)) (t : ℝ) : Measurable (flow Y t) :=
  ((show Measurable (fun _ : U n × E n => t) from measurable_const).smul
    ((measurable_shape Y).comp measurable_snd)).prodMk ((measurable_shape Y).comp
      (show Continuous (fun z : U n × E n => z.2+t • z.1.val) by fun_prop).measurable)

private theorem flow_tendsto (hs : 0 < s) (hx : (u,x) ∈ bundle (Y+s • unitBall n))
    (hd : DifferentiableAt ℝ (gauss Y) x) :
    Tendsto (fun t : ℝ => flow Y t (u,x)) (𝓝[>] 0) (𝓝 (0,shape Y x)) := by
  have h₀ : 0 < coreDist Y x := by rw [coreDist_eq hs.le hx]; exact hs
  have h₁ : Tendsto (fun t : ℝ => t • shape Y x) (𝓝[>] 0) (𝓝 0) := by
    have h := (show Continuous (fun t : ℝ => t • shape Y x) by fun_prop).continuousWithinAt
      (x := 0) (s := Ioi 0) |>.tendsto
    have he : (0 : ℝ) • shape Y x = 0 := by
      ext v : 1; exact zero_smul ℝ _
    rw [he] at h
    exact h
  have h₂ := tendsto_shape_offset h₀ hd
  rw [gauss_eq hs hx] at h₂
  exact h₁.prodMk_nhds h₂

private theorem flow_bound (hs : 0 < s) (hx : (u,x) ∈ bundle (Y+s • unitBall n))
    (ht : t ∈ Ioc (0 : ℝ) 1) :
    ‖(flow Y t (u,x)).1‖ ≤ s⁻¹ ∧ ‖(flow Y t (u,x)).2‖ ≤ s⁻¹ := by
  constructor
  · change ‖t • shape Y x‖ ≤ s⁻¹
    rw [norm_smul,Real.norm_of_nonneg ht.1.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (shape_bound hs hx)
  · change ‖shape Y (x+t • u.val)‖ ≤ s⁻¹
    obtain ⟨he,hb⟩ := parallel_point hs.le hx
    rw [he,add_assoc,←add_smul]
    have hp := add_pos hs ht.1
    exact (shape_bound hp (parallel_bundle hp.le hb)).trans
      (inv_anti₀ hs (le_add_of_nonneg_right ht.1.le))

variable [NeZero n]

private theorem tendsto_flow_integral (hn : 2 ≤ n)
    (hi : (interior (L : Set (E n))).Nonempty)
    (hs : 0 < s) (he : L = Y+s • unitBall n)
    {μ : Measure (U n × E n)} (hm : μ ≤ joint L)
    (f : U n → ℝ) (hf : Measurable f) (hb : ∃ b : ℝ, ∀ u, ‖f u‖ ≤ b)
    (v : U n → Blade n k) (hv : Continuous v) :
    Tendsto (fun t : ℝ => ∫ z, f z.1 * weight (v z.1) (flow Y t z) ∂μ) (𝓝[>] 0)
      (𝓝 (∫ z, f z.1 * ⟪curvature Y k z.2 (v z.1),v z.1⟫ ∂μ)) := by
  subst L
  let := joint_finite hn hi
  let := isFiniteMeasure_of_le _ hm
  obtain ⟨a,ha⟩ := hb
  obtain ⟨b,hb⟩ := weight_bound v hv s
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => ‖a‖ * b)
  · exact Eventually.of_forall fun t =>
      ((hf.comp measurable_fst).mul ((field_continuous v hv).measurable.comp
        (measurable_fst.prodMk (measurable_flow Y t)))).aestronglyMeasurable
  · filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    filter_upwards [ae_mono hm (joint_bundle hn hi)] with z hz
    obtain ⟨h₁,h₂⟩ := flow_bound hs (x := z.2) (u := z.1) hz ht
    rw [norm_mul]
    exact mul_le_mul ((ha _).trans (Real.le_norm_self _)) (hb z.1 _ _ h₁ h₂)
      (norm_nonneg _) (norm_nonneg _)
  · exact integrable_const _
  · filter_upwards [ae_mono hm (joint_bundle hn hi),ae_mono hm (gauss_ae_joint hn hs hi)]
      with z hz hd
    have h := (continuous_weight (v z.1)).continuousAt.tendsto.comp
      (flow_tendsto hs (x := z.2) (u := z.1) hz hd)
    have heq : weight (v z.1) (0,shape Y z.2) = ⟪curvature Y k z.2 (v z.1),v z.1⟫ := by
      have hi : (ContinuousLinearMap.id ℝ (E n)).det = 1 := LinearMap.det_id
      simp only [weight,add_zero,hi,abs_one,one_mul]
      rfl
    rw [heq] at h
    exact tendsto_const_nhds.mul h

theorem tendsto_field_patch (hn : 2 ≤ n) (hi : (C : Set (E n)) = (K : Set (E n)) ∩ L)
    (hC : (0 : E n) ∈ interior (C : Set (E n)))
    (hs : 0 < s) (he : L = Y+s • unitBall n)
    (f : U n → ℝ) (hf : Measurable f) (hb : ∃ b : ℝ, ∀ u, ‖f u‖ ≤ b) (v : U n → Blade n k) (hv : Continuous v) :
    Tendsto (fun t : ℝ =>
      ∫ z in Prod.fst ⁻¹' sectorL K L C,
        f z.1 * ⟪curvature C k z.2 (v z.1),v z.1⟫ ∂joint (C+t • unitBall n)) (𝓝[>] 0)
      (𝓝 (∫ z in Prod.snd ⁻¹' interior (K : Set (E n)),
        f z.1 * ⟪curvature Y k z.2 (v z.1),v z.1⟫ ∂joint L)) := by
  have hL : (0 : E n) ∈ interior (L : Set (E n)) :=
    interior_mono (hi.subset.trans inter_subset_right) hC
  apply (tendsto_flow_integral hn ⟨0,hL⟩ hs he Measure.restrict_le_self f hf hb v hv).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [field_patch_change hn hi hC hs he ht f hf hb v hv]
  apply integral_congr_ae
  filter_upwards with z
  exact mul_left_comm _ _ _

theorem tendsto_curvature_patch (hn : 2 ≤ n) (hi : (C : Set (E n)) = (K : Set (E n)) ∩ L)
    (hC : (0 : E n) ∈ interior (C : Set (E n)))
    (hs : 0 < s) (he : L = Y+s • unitBall n)
    (f : U n → ℝ) (hf : Measurable f) (hb : ∃ b : ℝ, ∀ u, ‖f u‖ ≤ b) (v : Blade n k) :
    Tendsto (fun t : ℝ =>
      ∫ z in Prod.fst ⁻¹' sectorL K L C,
        f z.1 * ⟪curvature C k z.2 v,v⟫ ∂joint (C+t • unitBall n)) (𝓝[>] 0)
      (𝓝 (∫ z in Prod.snd ⁻¹' interior (K : Set (E n)),
        f z.1 * ⟪curvature Y k z.2 v,v⟫ ∂joint L)) :=
  tendsto_field_patch hn hi hC hs he f hf hb (fun _ => v) continuous_const

end Dar.Boundary
