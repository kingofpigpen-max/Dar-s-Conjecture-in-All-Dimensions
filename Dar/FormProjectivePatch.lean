module

public import Dar.FormParametrization
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth

@[expose] public section

/-!
# Projective expressions for forms on a manifold

The local inputs specify the support functions, the parametrization
and the pullback of the flux. These determine the slope and error
of the energy per unit Riemannian volume.
-/

open Module Filter TauCeti Bundle MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Dar.Forms.Projective

noncomputable section

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]

structure Patch (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (n : ℕ) where
  b : OrthonormalBasis (Fin (n+1)) ℝ V
  ψ : V → M
  smooth : ContMDiff 𝓘(ℝ, V) I 3 ψ
  F : V → ℝ
  B : V → ℝ

namespace Patch

variable {M V : Type*} {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {n k : ℕ} (P : Patch I M V n) (o : TauCeti.Manifold.Orientation I M (Fin (n+1)))
  (α : RoughForm I M ℝ (k+1)) (φ : RoughForm I M ℝ n) (x : V)

def jacobian := parameterVolume P.b o P.ψ x

def slope : ℝ :=
  deriv (fun r : ℝ => P.F x ^ (k+2) *
    weightedPair P.b (hessian (P.B + r • P.F) x)
      (parameterPull P.ψ α x) (parameterPull P.ψ α x)) 0 / P.jacobian o x

def error (A : V →L[ℝ] V) : ℝ :=
  chartWeight P.b P.F P.B x * chartError P.b A P.F (parameterPull P.ψ α) x / P.jacobian o x

structure Valid : Prop where
  orient : 0 < P.jacobian o x
  defining : ContDiffAt ℝ 2 P.F x
  positive : 0 < P.F x
  support : ContDiffAt ℝ 3 P.B x
  convex : ∀ v : V, v ≠ 0 → 0 < ⟪hessian P.B x v,v⟫
  flux : parameterPull P.ψ φ =ᶠ[𝓝 x] chartFlux P.b P.F P.B (parameterPull P.ψ α)

variable {P o α φ x}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
  [RiemannianBundle (fun x : M => TangentSpace I x)] in
theorem pull_contDiff (P : Patch I M V n) (hα : IsSmoothForm I 2 α) :
    ContDiff ℝ 2 (parameterPull P.ψ α) := by
  have h : ContMDiff 𝓘(ℝ, V) I (2+1) P.ψ := by norm_num; exact P.smooth
  exact isSmoothForm_modelSpace_iff.mp (hα.mpullback h)

theorem Valid.metric_pos (p : P.Valid o α φ x) (v : V) (hv : v ≠ 0) :
    0 < metric P.F P.B x v v := by
  rw [← tensor_inner,tensor_hessian,_root_.smul_apply,real_inner_smul_left]
  exact mul_pos (inv_pos.mpr p.positive) (p.convex v hv)

theorem Valid.estimate [NeZero n] (p : P.Valid o α φ x)
    (hα : IsSmoothForm I 2 α) (hφ : IsSmoothForm I 1 φ)
    {A : V →L[ℝ] V} (hg : ∀ v w, metric P.F P.B x (A v) (A w) = ⟪v,w⟫) :
    (k+1 : ℝ) * P.slope o α x ≤ exteriorCoefficient o φ (P.ψ x) + P.error o α x A := by
  have he : exteriorCoefficient o φ (P.ψ x) * P.jacobian o x =
      extDeriv (chartFlux P.b P.F P.B (parameterPull P.ψ α)) x P.b :=
    (parameter_exterior P.b o ((P.smooth x).of_le (by norm_num)) hφ).trans
      (DFunLike.congr_fun p.flux.extDeriv_eq (P.b : Fin (n+1) → V))
  have h := chartEstimate_hessian P.b p.defining p.positive p.support hg
    (P.pull_contDiff hα).contDiffAt
  rw [← he] at h
  have h' := div_le_div_of_nonneg_right h p.orient.le
  rw [add_div,mul_div_cancel_right₀ _ p.orient.ne'] at h'
  rw [slope,error,← mul_div_assoc]
  exact h'

/-- Boundary data in the chart. The shape condition is uniform at
small levels by `uniform_regular_shape`. -/
structure Boundary (P : Patch I M V n) (f : M → ℝ) (α : RoughForm I M ℝ (k+1)) (x : V) : Prop where
  regular : fderiv ℝ (f ∘ P.ψ) x ≠ 0
  shape : ∀ v, 0 ≤ shapeValue P.F P.B (f ∘ P.ψ) x v
  absolute : ∀ᶠ y in 𝓝 x, f (P.ψ y) = f (P.ψ x) →
    (parameterPull P.ψ α y).curryLeft (levelNormal P.B (f ∘ P.ψ) y) = 0

theorem Valid.boundary [NeZero n] {f : M → ℝ} (p : P.Valid o α φ x)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f) (hα : IsSmoothForm I 2 α)
    (q : P.Boundary f α x) :
    mfderiv I 𝓘(ℝ, ℝ) f (P.ψ x) ≠ 0 ∧ 0 ≤ inwardCoefficient o f φ (P.ψ x) := by
  have hψ := (P.smooth x).mdifferentiableAt (by norm_num)
  have hfx := (hf (P.ψ x)).mdifferentiableAt (by norm_num)
  have hc : ContDiffAt ℝ 2 (f ∘ P.ψ) x :=
    contMDiffAt_iff_contDiffAt.mp ((hf (P.ψ x)).comp x ((P.smooth x).of_le (by norm_num)))
  have hn := levelNormal_negative p.convex q.regular
  constructor
  · intro h
    apply q.regular
    ext v
    have hd := mfderiv_comp_apply x hfx hψ v
    rw [h,_root_.zero_apply,mfderiv_eq_fderiv] at hd
    exact hd
  apply parameter_inward_nonneg P.b o hψ hfx p.orient hn
  intro z hz ho
  rw [p.flux.self_of_nhds]
  apply chart_boundary P.b (hc.of_le (by norm_num))
    (p.defining.differentiableAt (by norm_num)) p.positive (p.support.of_le (by norm_num))
    p.metric_pos ((P.pull_contDiff hα).differentiable (by norm_num) x)
    (levelNormal_differentiable p.support hc p.convex) hn.ne
    (fun _ => levelNormal_tangent (p.support.of_le (by norm_num)) p.convex p.positive.ne')
    _ q.absolute hz ho
  intro v _
  rw [← tensor_inner,tensor_hessian,_root_.smul_apply,real_inner_smul_left]
  exact mul_nonneg (inv_pos.mpr p.positive).le (q.shape v)

end Patch

end

end Dar.Forms.Projective
