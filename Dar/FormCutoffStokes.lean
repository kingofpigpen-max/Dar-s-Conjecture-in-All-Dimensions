module

public import Dar.FormCutoff
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.BoundarylessStokes

@[expose] public section

/-!
# Stokes' theorem for a superlevel set

Work on the ambient compact manifold without boundary. Applying
Stokes' theorem to a scalar function of the level times the flux form
gives the balance identity used by the cutoff argument.
-/

open TauCeti MeasureTheory Bundle Module
open scoped Manifold ContDiff

namespace Dar.Forms

noncomputable section

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold I M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  {n : ℕ} {f D N : M → ℝ} {φ : RoughForm I M ℝ n}

/-- The coefficient functions of `dφ` and `df ∧ φ` in the oriented
Riemannian volume. The second coefficient is the inward flux for
the superlevel set of `f`. -/
structure LevelFlux (o : TauCeti.Manifold.Orientation I M (Fin (n+1)))
    (f : M → ℝ) (φ : RoughForm I M ℝ n) (D N : M → ℝ) : Prop where
  regular : IsSmoothForm I 1 φ
  continuous_div : Continuous D
  continuous_inward : Continuous N
  exterior : ∀ x, mextDeriv φ x = D x • riemannianVolumeForm o x
  inward : ∀ x (v : Fin (n+1) → TangentSpace I x),
    (mextDeriv (RoughForm.ofFunction I f)).wedge φ x
      (v ∘ Fin.cast (show 0+1+n = n+1 by omega)) = N x * riemannianVolumeForm o x v

namespace LevelFlux

variable {o : TauCeti.Manifold.Orientation I M (Fin (n+1))}
  (P : LevelFlux o f φ D N) (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f)

include P hf in
omit [T2Space M] [CompactSpace M] [BoundarylessManifold I M] [MeasurableSpace M]
  [BorelSpace M] [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
theorem product (χ : ℝ → ℝ) (hχ : ContDiff ℝ 1 χ) :
    mextDeriv (fun y => χ (f y) • φ y) = fun x =>
      (χ (f x) * D x + deriv χ (f x) * N x) • riemannianVolumeForm o x := by
  funext x
  ext v
  have h₁ := hf.mdifferentiableAt (x := x) (by simp)
  have h₂ := (hχ.differentiable one_ne_zero (f x)).hasDerivAt
  have hc : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => χ (f y)) x :=
    h₂.differentiableAt.comp_mdifferentiableAt h₁
  have h := P.inward x v
  simp only [RoughForm.wedge_def,RoughForm.wedgeWith_apply'] at h
  rw [mextDeriv_fun_smul hc (P.regular.contMDiff.mdifferentiableAt (by simp)) v]
  simp only [RoughForm.wedge_def,RoughForm.wedgeWith_apply',
    mextDeriv_ofFunction_comp_of_hasDerivAt h₁ h₂,
    ContinuousAlternatingMap.pairedWedge_smul_left,ContinuousAlternatingMap.smul_apply,
    smul_eq_mul,h,P.exterior]
  ring

include P hf in
theorem balance : FluxBalance (riemannianVolume I M) f D N := by
  intro χ hχ
  let G (x : M) := χ (f x) * D x
  let J (x : M) := deriv χ (f x) * N x
  have hG : Continuous G := (hχ.continuous.comp hf.continuous).mul P.continuous_div
  have hJ : Continuous J := (hχ.continuous_deriv_one.comp hf.continuous).mul P.continuous_inward
  have hsum : Continuous (fun x => G x + J x) := hG.add hJ
  have hc : ContMDiff I 𝓘(ℝ, ℝ) 1 (fun y => χ (f y)) := hχ.comp_contMDiff hf
  have h := integralTopForm_mextDeriv_eq_zero o (P.regular.fun_smul hc)
    (HasCompactSupport.of_compactSpace _)
  rw [P.product hf χ hχ,integralTopForm_smul_riemannianVolumeForm o hsum
    (HasCompactSupport.of_compactSpace _),integral_add
      (hG.integrable_of_hasCompactSupport (.of_compactSpace _))
      (hJ.integrable_of_hasCompactSupport (.of_compactSpace _))] at h
  exact h

include P hf in
theorem superlevel {D' N' : M → ℝ} {η : RoughForm I M ℝ n}
    (Q : LevelFlux o f η D' N') {t : ℝ} (hn : ∀ x, f x = t → 0 ≤ N x)
    (hn' : ∀ x, f x = t → 0 < N' x) :
    (∫ x in {x | t < f x}, D x ∂riemannianVolume I M) ≤ 0 :=
  (P.balance hf).nonpos (Q.balance hf) hf.continuous P.continuous_div P.continuous_inward
    Q.continuous_div Q.continuous_inward hn hn'

end LevelFlux

end

end Dar.Forms
