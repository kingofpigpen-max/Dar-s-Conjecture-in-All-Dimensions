module

public import Dar.FormFrameBoundary
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

@[expose] public section

/-!
# Tangent vectors to a regular level

A rank-one correction of the identity straightens the level set and
has derivative the identity at the chosen point. Its local inverse
lifts a tangent line to a curve in the level.
-/

open Module Filter
open scoped RealInnerProductSpace Topology

namespace Dar.Forms.Projective

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {x v : V} {f : V → ℝ}

theorem level_curve (hf : ContDiffAt ℝ 1 f x)
    (hreg : ∃ z, fderiv ℝ f x z ≠ 0) (hv : fderiv ℝ f x v = 0) :
    ∃ γ : ℝ → V, γ 0 = x ∧ HasDerivAt γ v 0 ∧ ∀ᶠ t in 𝓝 0, f (γ t) = f x := by
  let L := fderiv ℝ f x
  obtain ⟨w,hw⟩ := hreg
  let z := (L w)⁻¹ • w
  have hz : L z = 1 := by rw [show z = (L w)⁻¹ • w from rfl,map_smul,smul_eq_mul]; exact inv_mul_cancel₀ hw
  let T := fun y => y + (f y - L y - (f x - L x)) • z
  have ht : T x = x := by simp [T]
  have hd : HasStrictFDerivAt T (ContinuousLinearEquiv.refl ℝ V : V →L[ℝ] V) x := by
    have hc : ContDiffAt ℝ 1 T x := by unfold T; fun_prop
    refine hc.hasStrictFDerivAt ?_ one_ne_zero
    have h : HasFDerivAt f L x := (hf.differentiableAt one_ne_zero).hasFDerivAt
    have h' := ((h.sub L.hasFDerivAt).sub_const (f x - L x)).smul_const z
    have hz' : (0 : V →L[ℝ] ℝ).smulRight z = 0 := by ext; simp
    simpa only [sub_self,hz',add_zero] using!
      (hasFDerivAt_id x).add h'
  let I := hd.localInverse T (ContinuousLinearEquiv.refl ℝ V) x
  have hI : I x = x := by simpa only [ht] using! hd.localInverse_apply_image
  have hI' : HasFDerivAt I (.id ℝ V) (x + (0 : ℝ) • v) := by
    simpa only [ht,zero_smul,add_zero] using! hd.to_localInverse.hasFDerivAt
  have hv' := hI'.comp_hasDerivAt 0 (line x v)
  refine ⟨fun t => I (x+t • v),by simpa using hI,by simpa using! hv',?_⟩
  have ha : ∀ᶠ y in 𝓝 (x + (0 : ℝ) • v), T (I y) = y := by
    simpa only [ht,zero_smul,add_zero] using! hd.eventually_right_inverse
  filter_upwards [(line x v).continuousAt.eventually ha] with t h
  have hl := congrArg L h
  change L v = 0 at hv
  simp only [T,map_add,map_smul,smul_eq_mul,hz,mul_one,hv,mul_zero] at hl
  linarith

variable {k m : ℕ} {F H : V → ℝ} {α : V → Form V (k+1)} {N : V → V}

/-- The comparison of scale and curvature at a regular boundary point
implies the boundary identity of the projective frame. -/
theorem level_boundary (b : OrthonormalBasis (Fin m) ℝ V)
    (hF : ContDiffAt ℝ 2 F x) (hx : 0 < F x) (hH : ContDiffAt ℝ 3 H x)
    (hg : ∀ v w, metric F H x v w = ⟪v,w⟫) (hα : ContDiffAt ℝ 2 α x)
    (n : Fin m) (hN : DifferentiableAt ℝ N x)
    {s : ℝ} (hs : 0 ≤ s) (hn : b n = s • F x • N x)
    (hf : ContDiffAt ℝ 1 f x) (hreg : fderiv ℝ f x (b n) ≠ 0)
    (ht : ∀ i, i ≠ n → fderiv ℝ f x (b i) = 0)
    (hzero : ∀ᶠ y in 𝓝 x, f y = f x → (α y).curryLeft (N y) = 0)
    (h : F x * ‖fderiv ℝ N x‖ ≤ -fderiv ℝ F x (N x))
    {q : ℝ} (hq : 0 ≤ q) :
    (frame b hF hx.ne' hH hg hα).BoundaryValue
      (q * flux b (α x) (fun i => covariant (gamma F) α (b i) x) n) := by
  refine frame_boundary b hF hx hH hg hα n hN hs hn (hzero.self_of_nhds rfl) ?_ h hq
  intro i hi
  obtain ⟨γ,hγ,hv,he⟩ := level_curve hf ⟨b n,hreg⟩ (ht i hi)
  refine ⟨γ,hγ,hv,?_⟩
  have hγ' : Tendsto γ (𝓝 0) (𝓝 x) := by simpa only [hγ] using hv.continuousAt.tendsto
  filter_upwards [he,hγ'.eventually hzero] with t ht hz using hz ht

end

end Dar.Forms.Projective
