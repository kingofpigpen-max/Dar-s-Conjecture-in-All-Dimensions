module

public import Dar.CurvatureApprox

@[expose] public section

/-!
# Weak continuity of curvature energies

A field on the normal sphere need not have constant coefficients.
Freeze its value at each normal, then use the local approximation
lemma for shape operators. The resulting continuity is uniform under
uniform changes in the scalar weight.
-/

open Set Metric ConvexBody Filter Topology MeasureTheory
open scoped RealInnerProductSpace Pointwise NNReal ENNReal
namespace Dar.Boundary.Smoothing
open Competitor ShapeTests

variable {n k : ℕ} [NeZero n] {K Y : ConvexBody (E n)} {s : ℝ}
  {q : U n → ℝ} {ω : U n → Blade n k}

noncomputable def action (K Y : ConvexBody (E n)) (q : U n → ℝ) (S : Set (U n))
    (ω : U n → Blade n k) : ℝ :=
  ∫ z in Prod.fst ⁻¹' S, q z.1 * ⟪curvature Y k z.2 (ω z.1),ω z.1⟫ ∂joint K

private noncomputable def weight (q : U n → ℝ) (ω : U n → Blade n k) (z : Data n) :=
  q z.1 * ⟪exteriorPower.map k z.2.toLinearMap (ω z.1),ω z.1⟫

omit [NeZero n] in
private theorem weight_continuous (hq : Continuous q) (hw : Continuous ω) :
    Continuous (weight q ω) := by
  have hc := (continuous_exteriorPower (V := E n) k).comp
    (continuous_snd (X := U n))
  exact (hq.comp continuous_fst).mul
    ((hc.clm_apply (hw.comp continuous_fst)).inner (hw.comp continuous_fst))

theorem action_univ (hn : 2 ≤ n) (hi : (interior (K : Set (E n))).Nonempty)
    (hq : Continuous q) (hw : Continuous ω) :
    action K Y q univ ω =
      ∫ x, q (normal K x) * ⟪curvature Y k x (ω (normal K x)),ω (normal K x)⟫ ∂surf K := by
  have hm : Measurable (fun z : U n × E n =>
      q z.1 * ⟪curvature Y k z.2 (ω z.1),ω z.1⟫) :=
    (weight_continuous hq hw).measurable.comp (measurable_fst.prodMk
      ((measurable_shape Y).comp measurable_snd))
  rw [action,preimage_univ,setIntegral_univ,joint,integral_map (ae_pair hn hi)
    hm.aestronglyMeasurable]

theorem action_integrable (hn : 2 ≤ n) (hs : 0 < s) (he : K = Y+s • unitBall n)
    (hi : (interior (K : Set (E n))).Nonempty) (hq : Continuous q) (hw : Continuous ω) :
    Integrable (fun z => q z.1 * ⟪curvature Y k z.2 (ω z.1),ω z.1⟫) (joint K) := by
  have hm : Measurable (fun z : U n × E n =>
      q z.1 * ⟪curvature Y k z.2 (ω z.1),ω z.1⟫) :=
    (weight_continuous hq hw).measurable.comp (measurable_fst.prodMk
      ((measurable_shape Y).comp measurable_snd))
  rw [joint,integrable_map_measure hm.aestronglyMeasurable (ae_pair hn hi)]
  exact integrable_shape_test hn hi hs he (weight_continuous hq hw)

private theorem stable_blade (hn : 2 ≤ n) (hk : k ≤ n) (hs : 0 < s)
    (v : Blade n k) :
    Stable s (n := n) (fun p => ⟪exteriorPower.map k p.2.toLinearMap v,v⟫) := by
  have h : Continuous (fun A : CurvatureOp n k => ⟪A v,v⟫) := by fun_prop
  refine ⟨h.comp ((continuous_exteriorPower k).comp continuous_snd),?_⟩
  exact fun _ hi _ hf => continuousAt_curvatureValue hn hk hs hi hf v

theorem continuousAt_action (hn : 2 ≤ n) (hk : k ≤ n) (hs : 0 < s)
    (hi : (0 : E n) ∈ interior (↑(Y+s • unitBall n) : Set (E n)))
    (hq : Continuous q) (hw : Continuous ω) :
    ContinuousAt (fun X => action (X+s • unitBall n) X q univ ω) Y := by
  have h : ContinuousAt (sample s (weight q ω)) Y := by
    apply continuousAt_sample hn hi hs (weight_continuous hq hw)
    intro u
    refine ⟨_,Stable.sum hn hs (fun _ : Unit => fun p =>
      ⟪exteriorPower.map k p.2.toLinearMap (ω u),ω u⟫)
      (fun _ => q) (fun _ => stable_blade hn hk hs (ω u)) (fun _ => hq),?_⟩
    intro T _
    simp [weight,mul_comm]
  apply h.congr_of_eventuallyEq
  have ht : Tendsto (fun X => X+s • unitBall n) (𝓝 Y) (𝓝 (Y+s • unitBall n)) :=
    tendsto_id.add tendsto_const_nhds
  filter_upwards [Convex.eventually_isOriginConvexBody_of_tendsto ht hi] with X hx
  exact action_univ (Y := X) hn ⟨0,hx.zero_mem_interior⟩ hq hw

theorem action_change_le (hn : 2 ≤ n) (hs : 0 < s)
    (hi : (interior (↑(Y+s • unitBall n) : Set (E n))).Nonempty)
    (hq : Continuous q) {q' : U n → ℝ} (hq' : Continuous q') (hw : Continuous ω)
    {δ : ℝ} (hd : ∀ u, |q' u-q u| ≤ δ) :
    |action (Y+s • unitBall n) Y q' univ ω - action (Y+s • unitBall n) Y q univ ω| ≤
      δ * action (Y+s • unitBall n) Y (fun _ => 1) univ ω := by
  have h₁ := action_integrable hn hs rfl hi hq hw
  have h₂ := action_integrable hn hs rfl hi hq' hw
  have h₀ := action_integrable hn hs rfl hi (continuous_const (y := 1)) hw
  simp only [action,preimage_univ,setIntegral_univ]
  rw [← integral_sub h₂ h₁,← integral_const_mul,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono_ae (h₂.sub h₁).norm (h₀.const_mul δ) ?_)
  filter_upwards [curvature_positive_ae_joint hn hs hi k] with z hz
  have hp : 0 ≤ ⟪curvature Y k z.2 (ω z.1),ω z.1⟫ := hz.2 (ω z.1)
  simp only [← sub_mul,Real.norm_eq_abs,abs_mul,one_mul]
  rw [abs_of_nonneg hp]
  exact mul_le_mul_of_nonneg_right (hd _) hp



theorem tendsto_action {ι : Type*} {l : Filter ι} {X : ι → ConvexBody (E n)}
    (hn : 2 ≤ n) (hk : k ≤ n) (hs : 0 < s)
    (hi : (0 : E n) ∈ interior (↑(Y+s • unitBall n) : Set (E n)))
    (hX : Tendsto X l (𝓝 Y)) (hq : Continuous q) {q' : ι → U n → ℝ}
    (hq' : ∀ i, Continuous (q' i)) (hlim : TendstoUniformly q' q l) (hw : Continuous ω) :
    Tendsto (fun i => action (X i+s • unitBall n) (X i) (q' i) univ ω) l
      (𝓝 (action (Y+s • unitBall n) Y q univ ω)) := by
  let f (B : ConvexBody (E n)) := action (B+s • unitBall n) B (fun _ => 1) univ ω
  have hf : Tendsto (fun i => f (X i)) l (𝓝 (f Y)) :=
    (continuousAt_action hn hk hs hi continuous_const hw).tendsto.comp hX
  have ha := (continuousAt_action hn hk hs hi hq hw).tendsto.comp hX
  rw [Metric.tendsto_nhds]
  intro ε hε
  let M := |f Y| + 1
  have hM : 0 < M := by unfold M; positivity
  have hd := div_pos (half_pos hε) hM
  filter_upwards [Convex.eventually_isOriginConvexBody_of_tendsto (hX.add
    (tendsto_const_nhds (x := s • unitBall n))) hi,
    hf.eventually (gt_mem_nhds (show f Y < M by dsimp [M]; linarith [le_abs_self (f Y)])),
    Metric.tendstoUniformly_iff.mp hlim _ hd,
    Metric.tendsto_nhds.mp ha _ (half_pos hε)] with i hi' hf' hlim' ha'
  have hb := action_change_le hn hs ⟨0,hi'.zero_mem_interior⟩ hq (hq' i) hw
    (δ := (ε/2)/M) (fun u => by rw [← Real.dist_eq,dist_comm]; exact (hlim' u).le)
  refine lt_of_le_of_lt (dist_triangle _ (action (X i+s • unitBall n) (X i) q univ ω) _) ?_
  rw [Real.dist_eq]
  have hc := hb.trans (mul_le_mul_of_nonneg_left hf'.le hd.le)
  rw [div_mul_cancel₀ _ hM.ne'] at hc
  exact (add_lt_add_of_le_of_lt hc ha').trans_eq (add_halves ε)

end Dar.Boundary.Smoothing
