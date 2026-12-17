module

public import Dar.FormStokes
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-!
# Monotonicity of the least energy

The class of competitors is fixed along the metric segment. A uniform
comparison of the norms gives continuity of the least energy. To obtain
monotonicity we need the derivative of the energy of a single minimizing
competitor at each parameter value. The minimizer itself need not
depend differentiably on the parameter.
-/

open Set Filter Bundle TauCeti
open scoped Topology Manifold ContDiff

namespace Dar.Forms

noncomputable section

variable {A : Type*} (J : ℝ → A → ℝ)

def leastEnergy (t : ℝ) : ℝ := sInf (range (J t))

theorem leastEnergy_eq {t : ℝ} {a : A} (ha : ∀ d, J t a ≤ J t d) :
    leastEnergy J t = J t a :=
  IsLeast.csInf_eq ⟨mem_range_self a,by rintro _ ⟨d,rfl⟩; exact ha d⟩

/-- Relative comparison of the energy at two parameter values. -/
def UniformComparison : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ a,
    J s a ≤ (1 + C * |s - t|) * J t a

theorem leastEnergy_continuous (hm : ∀ t ∈ Icc (0 : ℝ) 1, ∃ a, ∀ d, J t a ≤ J t d)
    (hu : UniformComparison J) : ContinuousOn (leastEnergy J) (Icc 0 1) := by
  obtain ⟨C,hC,h⟩ := hu
  have hle (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      leastEnergy J s ≤ (1 + C * |s - t|) * leastEnergy J t := by
    obtain ⟨a,ha⟩ := hm s hs
    obtain ⟨d,hd⟩ := hm t ht
    rw [leastEnergy_eq J ha,leastEnergy_eq J hd]
    exact (ha d).trans (h s hs t ht d)
  intro t ht
  let B (s : ℝ) := 1 + C * |s - t|
  have hb (s : ℝ) : 0 < B s := by unfold B; positivity
  have hb' : Tendsto B (𝓝[Icc 0 1] t) (𝓝 1) := by
    have hc : Continuous B := by unfold B; fun_prop
    simpa only [show B t = 1 from by simp [B]] using
      (hc.continuousWithinAt : ContinuousWithinAt B (Icc 0 1) t).tendsto
  have hl := (tendsto_const_nhds (x := leastEnergy J t)).div hb' one_ne_zero
  have hr := hb'.mul_const (leastEnergy J t)
  rw [div_one] at hl
  rw [one_mul] at hr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hr ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs
    rw [Pi.div_apply,div_le_iff₀ (hb s),mul_comm]
    simpa only [B,abs_sub_comm t s] using hle t ht s hs
  · filter_upwards [self_mem_nhdsWithin] with s hs using hle s hs t ht

/-- A one-sided envelope principle. Only a minimizing test curve
with nonpositive derivative at each point is needed. -/
theorem leastEnergy_antitone (hu : UniformComparison J)
    (htest : ∀ t ∈ Icc (0 : ℝ) 1, ∃ a, (∀ d, J t a ≤ J t d) ∧
      ∃ I : ℝ, HasDerivAt (fun s => J s a) I t ∧ I ≤ 0) :
    AntitoneOn (leastEnergy J) (Icc 0 1) := by
  have hm : ∀ t ∈ Icc (0 : ℝ) 1, ∃ a, ∀ d, J t a ≤ J t d := by
    intro t ht
    obtain ⟨a,ha,_⟩ := htest t ht
    exact ⟨a,ha⟩
  intro u hu' v hv huv
  have hsub : Icc u v ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hu'.1 hv.2
  refine image_le_of_liminf_slope_right_le_deriv_boundary
    ((leastEnergy_continuous J hm hu).mono hsub) (B := fun _ => leastEnergy J u)
    (B' := fun _ => 0) le_rfl continuousOn_const
    (fun x _ => (hasDerivAt_const x _).hasDerivWithinAt) ?_ (show v ∈ Icc u v from ⟨huv,le_rfl⟩)
  intro t ht r hr
  obtain ⟨a,ha,I,hd,hI⟩ := htest t (hsub (Ico_subset_Icc_self ht))
  have hlt : ∀ᶠ s in 𝓝[>] t, slope (fun z => J z a) t s < r :=
    hd.hasDerivWithinAt.limsup_slope_le' (lt_irrefl t) (lt_of_le_of_lt hI hr)
  apply Eventually.frequently
  filter_upwards [hlt,Ioc_mem_nhdsGT ht.2] with s hs hs'
  obtain ⟨d,hd'⟩ := hm s (hsub ⟨ht.1.trans hs'.1.le, hs'.2⟩)
  rw [slope_def_field,leastEnergy_eq J ha,leastEnergy_eq J hd']
  rw [slope_def_field] at hs
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right
    (sub_le_sub (hd' a) le_rfl) (sub_nonneg.mpr hs'.1.le)) hs

section Flux

variable {n k : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n+1)) ∞ M]
  [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- Approximation of one fixed-competitor derivative in a varying
metric. The smooth forms need only approximate the variation, with
both first-order residuals tending to zero. -/
structure FluxLimit (o : TauCeti.Manifold.Orientation (𝓡∂ (n+1)) M (Fin (n+1)))
    (k : ℕ) (I : ℝ) where
  metric : RiemannianBundle (fun x : M => TangentSpace (𝓡∂ (n+1)) x)
  continuous_metric : letI := metric
    IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n+1)))
      (fun x : M => TangentSpace (𝓡∂ (n+1)) x)
  weight : M → ℝ
  forms : ℕ → RoughForm (𝓡∂ (n+1)) M ℝ (k+1)
  flux : letI := metric
    ∀ i, FluxForm o weight (forms i)
  slope_limit : letI := metric
    letI := continuous_metric
    Tendsto (fun i => (flux i).slopeIntegral) atTop (𝓝 I)
  error_limit : letI := metric
    letI := continuous_metric
    Tendsto (fun i => (flux i).errorIntegral) atTop (𝓝 0)

variable (o : TauCeti.Manifold.Orientation (𝓡∂ (n+1)) M (Fin (n+1)))

theorem FluxLimit.nonpos {I : ℝ} (F : FluxLimit o k I) : I ≤ 0 := by
  let _ := F.metric
  let _ := F.continuous_metric
  exact FluxForm.slope_nonpos_of_tendsto F.flux F.slope_limit F.error_limit

/-- A smooth harmonic minimizer gives a constant sequence of
approximants. -/
def FluxLimit.of_harmonic
    [g : RiemannianBundle (fun x : M => TangentSpace (𝓡∂ (n+1)) x)]
    [hg : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n+1)))
      (fun x : M => TangentSpace (𝓡∂ (n+1)) x)]
    {w : M → ℝ} {α : RoughForm (𝓡∂ (n+1)) M ℝ (k+1)} (F : FluxForm o w α)
    (hd : ∀ x, differential (F.frame x).basis (F.frame x).first = 0)
    (hc : ∀ x, cotrace (F.frame x).basis (F.frame x).first = 0) :
    FluxLimit o k F.slopeIntegral where
  metric := g
  continuous_metric := hg
  weight := w
  forms _ := α
  flux _ := F
  slope_limit := tendsto_const_nhds
  error_limit := by
    have h : F.errorIntegral = 0 := by
      simp [FluxForm.errorIntegral,FrameData.error,hd,hc,square]
    exact (show Tendsto (fun _ : ℕ => F.errorIntegral) atTop (𝓝 F.errorIntegral) from
      tendsto_const_nhds).trans_eq (congrArg nhds h)

/-- The smooth-level monotonicity argument, starting from the
fixed-domain comparison of norms, attainment and the pointwise
geometric data of the approximants. -/
theorem antitone_of_flux (k : ℕ) (hu : UniformComparison J)
    (htest : ∀ t ∈ Icc (0 : ℝ) 1, ∃ a, (∀ d, J t a ≤ J t d) ∧
      ∃ I : ℝ, HasDerivAt (fun s => J s a) I t ∧ Nonempty (FluxLimit o k I)) :
    AntitoneOn (leastEnergy J) (Icc 0 1) := by
  refine leastEnergy_antitone J hu fun t ht => ?_
  obtain ⟨a,ha,I,hI,⟨F⟩⟩ := htest t ht
  exact ⟨a,ha,I,hI,FluxLimit.nonpos o F⟩

end Flux

end

end Dar.Forms
