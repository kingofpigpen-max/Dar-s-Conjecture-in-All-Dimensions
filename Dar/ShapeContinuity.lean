module

public import Dar.ShapeTests

@[expose] public section

/-!
# Continuity of integrated shape tests

The test functions obtained by pairing against the radius operators
of ellipsoids have continuous integrals. This property is preserved
by finite sums with continuous coefficients on the normal sphere,
and by uniform approximation on the compact set of admissible pairs.
-/

open Set ConvexBody Filter Topology MeasureTheory
open scoped RealInnerProductSpace Pointwise NNReal
namespace Dar.Boundary.ShapeTests
open Competitor

variable {n : ℕ} [NeZero n] {K Y : ConvexBody (E n)} {s : ℝ}
  {G H : Data n → ℝ}

noncomputable def sample (s : ℝ) (G : Data n → ℝ) (Y : ConvexBody (E n)) : ℝ :=
  ∫ x, G (normal (Y+s • unitBall n) x,shape Y x) ∂surf (Y+s • unitBall n)

def Stable (s : ℝ) (G : Data n → ℝ) : Prop :=
  Continuous G ∧ ∀ Y : ConvexBody (E n),
    (0 : E n) ∈ interior (↑(Y+s • unitBall n) : Set (E n)) →
    ∀ f : U n → ℝ, Continuous f →
      ContinuousAt (sample s (fun p => G p * f p.1)) Y

theorem Stable.continuousAt (h : Stable s G)
    (hi : (0 : E n) ∈ interior (↑(Y+s • unitBall n) : Set (E n))) :
    ContinuousAt (sample s G) Y := by
  simpa only [mul_one] using h.2 Y hi (fun _ => 1) continuous_const

theorem Stable.sum (hn : 2 ≤ n) (hs : 0 < s) {I : Type} [Fintype I]
    (H : I → Data n → ℝ) (w : I → U n → ℝ)
    (hH : ∀ i, Stable s (H i)) (hw : ∀ i, Continuous (w i)) :
    Stable s (fun p => ∑ i, H i p * w i p.1) := by
  refine ⟨continuous_finsetSum _ (fun i _ => (hH i).1.mul ((hw i).comp continuous_fst)),?_⟩
  intro Y hi f hf
  let T := fun i (p : Data n) => H i p * (w i p.1 * f p.1)
  have hT (i) : Continuous (T i) :=
    (hH i).1.mul (((hw i).mul hf).comp continuous_fst)
  have heq (X : ConvexBody (E n)) (hx : (0 : E n) ∈ interior (↑(X+s • unitBall n) : Set (E n))) :
      sample s (fun p => (∑ i, H i p * w i p.1) * f p.1) X = ∑ i, sample s (T i) X := by
    unfold sample
    simp only [Finset.sum_mul,mul_assoc]
    exact integral_finsetSum Finset.univ fun i _ =>
      integrable_shape_test hn ⟨0,hx⟩ hs rfl (hT i)
  have hsum : Tendsto (fun X => ∑ i, sample s (T i) X) (𝓝 Y) (𝓝 (∑ i, sample s (T i) Y)) :=
    tendsto_finsetSum _ fun i _ => (hH i).2 Y hi _ ((hw i).mul hf)
  rw [ContinuousAt,heq _ hi]
  apply hsum.congr'
  have ht : Tendsto (fun X => X+s • unitBall n) (𝓝 Y) (𝓝 (Y+s • unitBall n)) :=
    tendsto_id.add tendsto_const_nhds
  filter_upwards [Convex.eventually_isOriginConvexBody_of_tendsto ht hi] with X hx
  exact (heq _ hx.zero_mem_interior).symm

theorem ae_allowed (hn : 2 ≤ n)
    (hi : (0 : E n) ∈ interior (↑(Y+s • unitBall n) : Set (E n))) (hs : 0 < s) :
    ∀ᵐ x ∂surf (Y+s • unitBall n), (normal (Y+s • unitBall n) x,shape Y x) ∈ allowed n s := by
  filter_upwards [ae_frontier _, gauss_ae_surf hn hs ⟨0,hi⟩] with x hx hd
  have h := mem_bundle_iff.mpr (normal_spec ⟨0,hi⟩ hx)
  have h₀ : 0 < coreDist Y x := by rw [coreDist_eq hs.le h]; exact hs
  exact ⟨shape_bound hs h,shape_positive h₀ hd,by rw [←gauss_eq hs h,shape_normal h₀ hd]⟩

private noncomputable def mass (s : ℝ) (Y : ConvexBody (E n)) : ℝ :=
  ∫ _ : U n, (1 : ℝ) ∂areaMeasure (n-1) (Y+s • unitBall n)

omit [NeZero n] in
private theorem continuous_mass (n : ℕ) (s : ℝ) :
    Continuous (mass (n := n) s) :=
  (continuous_integral_areaMeasure (n-1) ⟨fun _ => 1,continuous_const⟩).comp
    (continuous_id.add continuous_const)

private theorem mass_eq (hn : 2 ≤ n)
    (hi : (0 : E n) ∈ interior (↑(Y+s • unitBall n) : Set (E n))) :
    mass s Y = (surf (Y+s • unitBall n)).real univ := by
  rw [mass,←area_map hn ⟨0,hi⟩,integral_map (ae_normal hn ⟨0,hi⟩)
    aestronglyMeasurable_const,integral_const,smul_eq_mul,mul_one]

private theorem sample_bound (hn : 2 ≤ n)
    (hi : (0 : E n) ∈ interior (↑(Y+s • unitBall n) : Set (E n))) (hs : 0 < s)
    (hG : Continuous G) (hH : Continuous H) {δ : ℝ}
    (he : ∀ p ∈ allowed n s, ‖H p-G p‖ ≤ δ) :
    dist (sample s H Y) (sample s G Y) ≤ δ * mass s Y := by
  let := surf_finite hn ⟨0,hi⟩
  rw [dist_eq_norm,sample,sample,←integral_sub (integrable_shape_test hn ⟨0,hi⟩ hs rfl hH)
    (integrable_shape_test hn ⟨0,hi⟩ hs rfl hG),mass_eq hn hi]
  exact norm_integral_le_of_norm_le_const ((ae_allowed hn hi hs).mono fun _ hp => he _ hp)

theorem continuousAt_sample (hn : 2 ≤ n)
    (hi : (0 : E n) ∈ interior (↑(Y+s • unitBall n) : Set (E n))) (hs : 0 < s)
    (hG : Continuous G)
    (hl : ∀ u : U n, ∃ H, Stable s H ∧ ∀ A, (u,A) ∈ allowed n s → H (u,A) = G (u,A)) :
    ContinuousAt (sample s G) Y := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let M := mass s Y + 1
  have hm : mass s Y < M := lt_add_one _
  have hp : 0 < M := lt_of_le_of_lt (by rw [mass_eq hn hi]; exact measureReal_nonneg) hm
  let δ := (ε/3) / M
  have hd : 0 < δ := by unfold δ; positivity
  have hδ : δ * M = ε/3 := div_mul_cancel₀ _ hp.ne'
  obtain ⟨H,hH,he⟩ := local_approximation (fun _ h => h.1) (Stable.sum hn hs) hG hl hd
  have ht : Tendsto (fun X => X+s • unitBall n) (𝓝 Y) (𝓝 (Y+s • unitBall n)) :=
    tendsto_id.add tendsto_const_nhds
  filter_upwards [Convex.eventually_isOriginConvexBody_of_tendsto ht hi,
    (continuous_mass n s).continuousAt.eventually_lt_const hm,
    (hH.continuousAt hi).tendsto.eventually
      (Metric.ball_mem_nhds _ (show 0 < ε/3 by positivity))] with X hX hm' he'
  have h₁ := (sample_bound hn hX.zero_mem_interior hs hG hH.1 he).trans
    (mul_le_mul_of_nonneg_left hm'.le hd.le)
  have h₂ := (sample_bound hn hi hs hG hH.1 he).trans
    (mul_le_mul_of_nonneg_left hm.le hd.le)
  rw [dist_comm] at h₁
  calc
    _ ≤ dist (sample s G X) (sample s H X) + dist (sample s H X) (sample s G Y) :=
      dist_triangle _ _ _
    _ ≤ dist (sample s G X) (sample s H X) +
        (dist (sample s H X) (sample s H Y) + dist (sample s H Y) (sample s G Y)) :=
      add_le_add le_rfl (dist_triangle _ _ _)
    _ < ε := by linarith only [h₁,h₂,he',hδ]

end Dar.Boundary.ShapeTests
