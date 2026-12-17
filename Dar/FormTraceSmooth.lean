module

public import Dar.FormTraceTransition

@[expose] public section

/-!
# Smoothness of the trace

The metric only needs to be smooth on the positive region. A cutoff
in the defining function extends the resulting trace to a global
smooth form agreeing with it on a neighborhood of the closed level.
-/


open Module Filter TauCeti Bundle Set
open scoped Manifold ContDiff Topology

namespace Dar.Forms

noncomputable section

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {n : ℕ} {f : M → ℝ} {t : ℝ}

def SmoothAt (φ : RoughForm I M ℝ n) (u : M) : Prop :=
  ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin n]→L[ℝ] ℝ)) ∞
    (fun v => TotalSpace.mk' (E [⋀^Fin n]→L[ℝ] ℝ) v (φ v)) u

theorem smoothAt_model {φ : RoughForm 𝓘(ℝ, E) E ℝ n} {x : E}
    (h : ContDiffAt ℝ (E := E) (F := Form E n) ∞ φ x) :
    SmoothAt (I := 𝓘(ℝ, E)) (M := E) (n := n) φ x := by
  apply contMDiffAt_form_of_contDiffWithinAt_inChartAt_self
  simp only [RoughForm.inChartAt_modelSpace,modelWithCornersSelf_coe,range_id]
  exact h

theorem smooth_extension {ι : Type*} {U : ι → Set M} (φ : ι → RoughForm I M ℝ n)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (ht : 0 < t) (ho : ∀ i, IsOpen (U i))
    (hc : ∀ u, 0 < f u → ∃ i, u ∈ U i)
    (hr : ∀ i u, u ∈ U i → SmoothAt (φ i) u)
    (he : ∀ i j u, u ∈ U i → u ∈ U j → φ i u = φ j u) :
    ∃ Φ : RoughForm I M ℝ n, IsSmoothForm I ∞ Φ ∧
      ∀ i u, u ∈ U i → t ≤ f u → ∀ᶠ v in 𝓝 u, Φ v = φ i v := by
  classical
  let θ : M → ℝ := fun u => Real.smoothTransition ((3 * f u - t) / t)
  have hθ : ContMDiff I 𝓘(ℝ, ℝ) ∞ θ :=
    ((Real.smoothTransition.contDiff (n := ⊤)).comp
      (show ContDiff ℝ ∞ (fun y : ℝ => (3 * y - t) / t) by fun_prop)).comp_contMDiff hf
  have hs : tsupport θ ⊆ {u | 0 < f u} := by
    refine (closure_minimal (s := Function.support θ) (t := {u | t/3 ≤ f u}) ?_
      (isClosed_le continuous_const hf.continuous)).trans ?_
    · rw [Function.support_subset_iff']
      intro u hu
      change ¬ t/3 ≤ f u at hu
      exact Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) ht.le)
    · intro u hu
      exact lt_of_lt_of_le (div_pos ht (by norm_num : (0 : ℝ) < 3)) hu
  let η : RoughForm I M ℝ n := fun u =>
    if h : 0 < f u then φ (hc u h).choose u else 0
  have hη (i : ι) (u : M) (hu : u ∈ U i) (hp : 0 < f u) : η u = φ i u := by
    dsimp only [η]
    rw [dite_eq_left hp]
    exact he _ i u (hc u hp).choose_spec hu
  have hdom : IsOpen {u | 0 < f u} := isOpen_lt continuous_const hf.continuous
  refine ⟨fun u => θ u • η u,?_,?_⟩
  · rw [isSmoothForm_def]
    refine hθ.contMDiffOn.smul_section_of_tsupport hdom hs fun u hu => ?_
    obtain ⟨i,hi⟩ := hc u hu
    apply ContMDiffAt.contMDiffWithinAt
    apply (hr i u hi).congr_of_eventuallyEq
    filter_upwards [hdom.mem_nhds hu,(ho i).mem_nhds hi] with v hv hv'
    rw [hη i v hv' hv]
  · intro i u hu htu
    have h : 2*t/3 < f u := by linarith
    filter_upwards [(ho i).mem_nhds hu,hf.continuous.continuousAt.eventually
      (lt_mem_nhds h)] with v hv hv'
    change 2*t/3 < f v at hv'
    have ht' : θ v = 1 := Real.smoothTransition.one_of_one_le
      ((le_div_iff₀ ht).mpr (by linarith))
    rw [ht',one_smul,hη i v hv (by linarith)]

namespace Projective

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {k : ℕ} {x : V} {F B : V → ℝ} {α : V → Form V (k+1)}

omit [FiniteDimensional ℝ V] in
theorem covariant_smooth {w : V → V} (hF : ContDiffAt ℝ ∞ F x) (hx : F x ≠ 0)
    (hα : ContDiffAt ℝ ∞ α x) (hw : ContDiffAt ℝ ∞ w x) :
    ContDiffAt ℝ ∞ (fun y => covariantLinear F α y (w y)) x := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ F) x := hF.fderiv_right (by simp)
  have hr : ContDiffAt ℝ ∞ (fun y => rate F y (w y)) x := (hd.clm_apply hw).div hF hx
  have hs := ((ContinuousLinearMap.smulRightL ℝ V V).contDiff.contDiffAt.comp x
    ((hF.inv hx).smul hd)).clm_apply hw
  have hg : ContDiffAt ℝ ∞ (fun y => gamma F y (w y)) x :=
    (hr.smul (contDiffAt_const (c := ContinuousLinearMap.id ℝ V))|>.add hs).neg
  have hl := (hα.fderiv_right (m := ∞) (by simp)).clm_apply hw
  have hh := ((action (k+1)).contDiff.contDiffAt.comp x hα).clm_apply hg
  exact hl.sub hh

theorem metricTrace_smooth (b : OrthonormalBasis (Fin (n+1)) ℝ V)
    (hF : ContDiffAt ℝ ∞ F x) (hx : F x ≠ 0) (hB : ContDiffAt ℝ ∞ B x)
    (hi : (tensor F B x).IsInvertible) (hα : ContDiffAt ℝ ∞ α x) :
    ContDiffAt ℝ ∞ (metricTrace b F B α) x := by
  have hM : ContDiffAt ℝ ∞ (tensor F B) x := by
    rw [show tensor F B = fun z => (F z)⁻¹ • hessian B z from funext (tensor_hessian F B)]
    exact (hF.inv hx).smul (hessian_smooth hB)
  let C : Form V (k+1) →L[ℝ] V →L[ℝ] Form V k :=
    ContinuousAlternatingMap.curryLeftLI.toContinuousLinearMap
  unfold metricTrace
  apply ContDiffAt.sum
  intro i _
  exact (C.contDiff.contDiffAt.comp x (covariant_smooth hF hx hα
    ((hM.clm_inverse hi).clm_apply (contDiffAt_const (c := b i))))).clm_apply contDiffAt_const

end Projective

end

end Dar.Forms
