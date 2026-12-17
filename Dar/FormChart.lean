module

public import Dar.FormLevel

@[expose] public section

/-!
# Exterior derivative of the chart flux

The parallel volume `density` applied to a first-order parallel frame
has zero derivative at the base point. Thus differentiating the
signed components of a flux form in this frame gives precisely the
contraction of its exterior derivative with the volume density.
-/

open Module Filter
open scoped RealInnerProductSpace Topology

namespace Dar.Forms.Projective

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n k : ℕ} (b : OrthonormalBasis (Fin (n+1)) ℝ V)
  {x : V} {F H : V → ℝ} {α : V → Form V (k+1)} {ω : V → Form V n}

/-- Alternation evaluated on the frame. -/
theorem differential_frame (D : Fin (n+1) → Form V n) :
    differential b D b = ∑ i, (-1 : ℝ) ^ i.val * D i (i.removeNth b) := by
  let A := ∑ i, (innerSL ℝ (b i)).smulRight (D i)
  have hA (j : Fin (n+1)) : A (b j) = D j := by
    simp [A,_root_.sum_apply,orthonormal_iff_ite.mp b.orthonormal]
  have he := congrArg (fun T : Form V (n+1) => T b) (alternation b A)
  simp only [ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply,
    ContinuousAlternatingMap.alternatizeUncurryFin_apply,hA,zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one] at he
  exact he.symm

theorem extDeriv_frame [NeZero n] (F : V → ℝ) (ω : V → Form V n) (x : V) :
    extDeriv ω x b = ∑ i, (-1 : ℝ) ^ i.val *
      covariant (gamma F) ω (b i) x (i.removeNth b) := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m =>
    rw [← differential_eq b ω F,differential_frame]

/-- Evaluation of the parallel density on the moving frame. -/
def parallelVolume (F : V → ℝ) (x v : V) (t : ℝ) : ℝ :=
  density (n+1) F (x+t • v) * (components b (transport F x v t)).det

omit [FiniteDimensional ℝ V] in
theorem parallelVolume_zero (F : V → ℝ) (x v : V) :
    parallelVolume b F x v 0 = density (n+1) F x := by
  simp [parallelVolume,transport_zero,components_id]

omit [FiniteDimensional ℝ V] in
theorem parallelVolume_derivative (hF : DifferentiableAt ℝ F x) (hx : F x ≠ 0) (v : V) :
    HasDerivAt (parallelVolume b F x v) 0 0 := by
  have hd := density_derivative b hF hx v
  rw [Fintype.card_fin] at hd
  have he := det_derivative b (transport_derivative F x v) (transport_zero F x v)
  refine (hd.mul he).congr_deriv ?_
  simp only [transport_zero,components_id,Matrix.det_one,mul_one,zero_smul,add_zero,
    _root_.neg_apply,gamma_apply,inner_neg_right,Finset.sum_neg_distrib]
  ring

def signedComponent (F : V → ℝ) (ω : V → Form V n) (x : V) (i : Fin (n+1)) (t : ℝ) : ℝ :=
  parallelVolume b F x (b i) t *
    ((-1 : ℝ) ^ i.val * valueCurve F ω x (b i) t (i.removeNth b))

omit [FiniteDimensional ℝ V] in
theorem component_derivative (hF : DifferentiableAt ℝ F x) (hx : F x ≠ 0)
    (hω : DifferentiableAt ℝ ω x) (i : Fin (n+1)) :
    HasDerivAt (signedComponent b F ω x i)
      (density (n+1) F x * ((-1 : ℝ) ^ i.val *
        covariant (gamma F) ω (b i) x (i.removeNth b))) 0 := by
  have hd := (ContinuousAlternatingMap.apply ℝ V ℝ (i.removeNth b)).hasFDerivAt.comp_hasDerivAt
    0 (value_derivative F hω (b i))
  simpa only [parallelVolume_zero,zero_mul,zero_add,ContinuousAlternatingMap.apply_apply]
    using! (parallelVolume_derivative b hF hx (b i)).mul
      (hd.const_mul ((-1 : ℝ) ^ i.val))

theorem trace_extDeriv [NeZero n] (hF : DifferentiableAt ℝ F x) (hx : F x ≠ 0)
    (hω : DifferentiableAt ℝ ω x) :
    HasDerivAt (fun t => ∑ i, signedComponent b F ω x i t)
      (density (n+1) F x * extDeriv ω x b) 0 := by
  rw [extDeriv_frame b F,Finset.mul_sum]
  exact HasDerivAt.fun_sum fun i _ => component_derivative b hF hx hω i

/-- Coordinate expression for a flux form in the parallel frames.
This involves values only. -/
def RepresentsFlux (F H : V → ℝ) (α : V → Form V (k+1)) (ω : V → Form V n) (x : V) : Prop :=
  ∀ i : Fin (n+1), ∀ᶠ t in 𝓝 (0 : ℝ),
    signedComponent b F ω x i t =
      weightedFlux b (metricCurve F H x (b i) t) (valueCurve F α x (b i) t)
        (fun j => firstCurve F α x (b i) (b j) t) i

/-- The volume identity required by Stokes' theorem. -/
theorem chart_flux [NeZero n] (hF : ContDiffAt ℝ 2 F x) (hx : F x ≠ 0)
    (hH : ContDiffAt ℝ 3 H x) (hg : ∀ v w, metric F H x v w = ⟪v,w⟫)
    (hα : ContDiffAt ℝ 2 α x) (hω : DifferentiableAt ℝ ω x)
    (hrep : RepresentsFlux b F H α ω x) :
    density (n+1) F x * extDeriv ω x b =
      (∑ i, square (covariant (gamma F) α (b i) x)) -
      (square (extDeriv α x) +
        square (cotrace b fun i => covariant (gamma F) α (b i) x)) +
      (k+1 : ℝ) * variation b (fun j => dualHessian F F x (b j)) (α x) := by
  have he : fluxCurve b F H α x =ᶠ[𝓝 0] fun t => ∑ i, signedComponent b F ω x i t := by
    filter_upwards [eventually_all.mpr hrep] with t ht
    exact Finset.sum_congr rfl fun i _ => (ht i).symm
  rw [← flux_divergence b hF hx hH hg hα]
  exact ((trace_extDeriv b (hF.differentiableAt (by simp)) hx hω).congr_of_eventuallyEq he).deriv.symm

end

end Dar.Forms.Projective
