module

public import Dar.FormFlux
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Stokes
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Positivity
public import TauCeti.Geometry.Manifold.Riemannian.VolumeForm.Measure

@[expose] public section

/-!
# The integrated variation estimate

Stokes' theorem on a compact manifold with boundary gives the
inequality for an arbitrary smooth form with zero normal contraction.
The geometric identifications are pointwise. The error is the sum
of the two squared first-order residuals.
-/

open TauCeti MeasureTheory Bundle Module
open scoped RealInnerProductSpace Manifold ContDiff

namespace Dar.Forms

noncomputable section

section Pointwise

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {k m : ℕ}

/-- Data in an orthonormal frame at a single point of the domain. -/
structure FrameData (m : ℕ) (α : Form V (k+1)) where
  basis : OrthonormalBasis (Fin m) ℝ V
  first : Fin m → Form V (k+1)
  second : Fin m → Fin m → Form V (k+1)
  c : Fin m → V
  symmetric : ∀ i j, ⟪basis i,c j⟫ = ⟪basis j,c i⟫
  commutator : ∀ j i, second j i - second i j = curvature basis c α j i
  parallel : ParallelData basis α first second

namespace FrameData

variable {α : Form V (k+1)} (P : FrameData m α)

def derivative : ℝ := variation P.basis P.c α

def gradientSq : ℝ := ∑ i, square (P.first i)

def error : ℝ := square (differential P.basis P.first) + square (cotrace P.basis P.first)

def divergence : ℝ := deriv P.parallel.traceCurve 0

theorem gradientSq_nonneg : 0 ≤ P.gradientSq :=
  Finset.sum_nonneg fun _ _ => square_nonneg _

theorem divergence_eq :
    P.divergence = P.gradientSq - P.error + (k+1 : ℝ) * P.derivative := by
  rw [divergence,P.parallel.divergence P.c P.symmetric P.commutator]
  unfold gradientSq error derivative
  ring

/-- At a boundary point the designated frame vector is normal. The
tangential derivative of the normal is given by A, with nonnegative
symmetric part on the tangent hyperplane. -/
def BoundaryValue (y : ℝ) : Prop :=
  ∃ (n : Fin m) (A : Fin m → V) (q : ℝ), 0 ≤ q ∧
    y = q * flux P.basis α P.first n ∧
    α.curryLeft (P.basis n) = 0 ∧
    (∀ i, i ≠ n → (P.first i).curryLeft (P.basis n) = -α.curryLeft (A i)) ∧
    (∀ v : Fin m → ℝ, v n = 0 → 0 ≤ ∑ i, ∑ j, ⟪P.basis j,A i⟫ * v j * v i)

theorem boundary_nonpos {y : ℝ} (h : P.BoundaryValue y) : y ≤ 0 := by
  obtain ⟨n,A,q,hq,rfl,hn,ht,hA⟩ := h
  exact mul_nonpos_of_nonneg_of_nonpos hq (flux_nonpos P.basis α P.first n hn A ht hA)

end FrameData

end Pointwise

section Stokes

variable {n k : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n+1)) ∞ M]
  [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡∂ (n+1)) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n+1)))
    (fun x : M => TangentSpace (𝓡∂ (n+1)) x)]

local instance : IsManifold (𝓡 n) 1 ((𝓡∂ (n+1)).boundary M) :=
  isManifold_boundary M

/-- The flux form and its local expressions in the interior and on
the boundary. The top-degree form and all volume densities use the
same orientation. -/
structure FluxForm (o : TauCeti.Manifold.Orientation (𝓡∂ (n+1)) M (Fin (n+1)))
    (w : M → ℝ) (α : RoughForm (𝓡∂ (n+1)) M ℝ (k+1)) where
  frame : ∀ x : M, FrameData (n+1) (α x)
  form : RoughForm (𝓡∂ (n+1)) M ℝ n
  regular : IsSmoothForm (𝓡∂ (n+1)) 1 form
  positive : ∀ x, 0 < w x
  volume : ∀ x, mextDeriv form x =
    (w x * (frame x).divergence) • riemannianVolumeForm o x
  boundary : ∀ x : (𝓡∂ (n+1)).boundary M,
    ∀ p : Basis (Fin n) ℝ (TangentSpace (𝓡 n) x),
      p.orientation = (boundaryOrientation o).orientationAt x →
      (frame x.val).BoundaryValue (boundaryRestriction form x p)
  continuous_gradient : Continuous (fun x => w x * (frame x).gradientSq)
  continuous_error : Continuous (fun x => w x * (frame x).error)
  continuous_derivative : Continuous (fun x => w x * (frame x).derivative)

namespace FluxForm

variable {o : TauCeti.Manifold.Orientation (𝓡∂ (n+1)) M (Fin (n+1))}
  {w : M → ℝ} {α : RoughForm (𝓡∂ (n+1)) M ℝ (k+1)}
  (F : FluxForm o w α)

def slopeIntegral : ℝ :=
  ∫ x, w x * (F.frame x).derivative ∂riemannianVolume (𝓡∂ (n+1)) M

def gradientIntegral : ℝ :=
  ∫ x, w x * (F.frame x).gradientSq ∂riemannianVolume (𝓡∂ (n+1)) M

def errorIntegral : ℝ :=
  ∫ x, w x * (F.frame x).error ∂riemannianVolume (𝓡∂ (n+1)) M

omit [NeZero n] [T2Space M] in
theorem gradient_nonneg : 0 ≤ F.gradientIntegral :=
  integral_nonneg fun x => mul_nonneg (F.positive x).le (F.frame x).gradientSq_nonneg

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n+1)))
    (fun x : M => TangentSpace (𝓡∂ (n+1)) x)] in
theorem boundary_integral_nonpos :
    integralTopForm (boundaryOrientation o) (boundaryRestriction F.form) ≤ 0 := by
  have h : 0 ≤ integralTopForm (boundaryOrientation o)
      ((-1 : ℝ) • boundaryRestriction F.form) := by
    apply integralTopForm_nonneg
    intro x p hp
    change 0 ≤ (-1 : ℝ) * boundaryRestriction F.form x p
    rw [neg_one_mul,neg_nonneg]
    exact (F.frame x.val).boundary_nonpos (F.boundary x p hp)
  rwa [integralTopForm_smul,neg_one_mul,neg_nonneg] at h

/-- The weighted integral estimate with the two first-order errors.
Only pointwise identities enter as hypotheses. -/
theorem estimate :
    (k+1 : ℝ) * F.slopeIntegral ≤ F.errorIntegral - F.gradientIntegral := by
  let μ := riemannianVolume (𝓡∂ (n+1)) M
  let G (x : M) := w x * (F.frame x).gradientSq
  let E (x : M) := w x * (F.frame x).error
  let D (x : M) := w x * (F.frame x).derivative
  have he : mextDeriv F.form =
      fun x => (G x - E x + (k+1 : ℝ) * D x) • riemannianVolumeForm o x := by
    funext x
    rw [F.volume,(F.frame x).divergence_eq]
    unfold G E D
    rw [mul_add,mul_sub,mul_left_comm (w x) (k+1 : ℝ)]
  have hcont : Continuous (fun x => G x - E x + (k+1 : ℝ) * D x) :=
    (F.continuous_gradient.sub F.continuous_error).add
      (continuous_const.mul F.continuous_derivative)
  have hg : Integrable G μ :=
    F.continuous_gradient.integrable_of_hasCompactSupport (.of_compactSpace _)
  have herr : Integrable E μ :=
    F.continuous_error.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hd : Integrable D μ :=
    F.continuous_derivative.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hi := F.boundary_integral_nonpos
  rw [← integralTopForm_mextDeriv o F.regular (HasCompactSupport.of_compactSpace _),he,
    integralTopForm_smul_riemannianVolumeForm o hcont (HasCompactSupport.of_compactSpace _),
    integral_add (show Integrable (fun x => G x - E x) μ from hg.sub herr)
      (hd.const_mul (k+1 : ℝ)),integral_sub hg herr,integral_const_mul] at hi
  change F.gradientIntegral - F.errorIntegral + (k+1 : ℝ) * F.slopeIntegral ≤ 0 at hi
  linarith

/-- Formula (C.2) for a closed, coclosed representative. -/
theorem harmonic_estimate
    (hd : ∀ x, differential (F.frame x).basis (F.frame x).first = 0)
    (hc : ∀ x, cotrace (F.frame x).basis (F.frame x).first = 0) :
    (k+1 : ℝ) * F.slopeIntegral ≤ -F.gradientIntegral := by
  have h : F.errorIntegral = 0 := by
    simp [errorIntegral,FrameData.error,hd,hc,square]
  simpa only [h,zero_sub] using F.estimate

/-- An estimate on approximants suffices. One needs convergence of the
variation and decay of the first-order residuals, with no convergence
assumption on the full gradient. -/
theorem slope_nonpos_of_tendsto {a : ℕ → RoughForm (𝓡∂ (n+1)) M ℝ (k+1)}
    (G : ∀ i, FluxForm o w (a i)) {I : ℝ}
    (hI : Filter.Tendsto (fun i => (G i).slopeIntegral) Filter.atTop (nhds I))
    (he : Filter.Tendsto (fun i => (G i).errorIntegral) Filter.atTop (nhds 0)) :
    I ≤ 0 := by
  have h : (k+1 : ℝ) * I ≤ 0 :=
    le_of_tendsto_of_tendsto' (hI.const_mul _) he fun i =>
      (G i).estimate.trans (sub_le_self _ (G i).gradient_nonneg)
  exact nonpos_of_mul_nonpos_right h (by positivity)

end FluxForm

end Stokes

end

end Dar.Forms
