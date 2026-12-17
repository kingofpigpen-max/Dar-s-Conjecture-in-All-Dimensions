module

public import Dar.FormTangentSign
public import TauCeti.Geometry.Manifold.DifferentialForm.Naturality

@[expose] public section

/-!
# Flux coefficients in a parametrization

Naturality of exterior differentiation and of the wedge product
expresses the two global coefficients through ordinary Euclidean
derivatives. Both identities use the signed volume of the image
frame in the same parametrization.
-/

open Module Filter TauCeti Bundle ContinuousAlternatingMap
open scoped Manifold ContDiff Topology

namespace Dar.Forms

noncomputable section

variable {E H M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {n k : ℕ} (b : OrthonormalBasis (Fin (n+1)) ℝ V)
  (o : TauCeti.Manifold.Orientation I M (Fin (n+1)))
  {ψ : V → M} {x : V} {φ : RoughForm I M ℝ n} {f : M → ℝ}

def parameterPull (ψ : V → M) (φ : RoughForm I M ℝ k) : V → Form V k :=
  mpullback 𝓘(ℝ, V) I ψ φ

def parameterVolume (ψ : V → M) (x : V) : ℝ :=
  riemannianVolumeForm o (ψ x) (fun i => mfderiv 𝓘(ℝ, V) I ψ x (b i))

omit [FiniteDimensional ℝ V] in
theorem parameter_exterior (hψ : ContMDiffAt 𝓘(ℝ, V) I 2 ψ x) (hφ : IsSmoothForm I 1 φ) :
    exteriorCoefficient o φ (ψ x) * parameterVolume b o ψ x =
      extDeriv (parameterPull ψ φ) x b := by
  let v := fun i => mfderiv 𝓘(ℝ, V) I ψ x (b i)
  have h := coefficient_apply o rfl (mextDeriv φ) (ψ x) v
  have he := mpullback_mextDeriv_at hψ (hφ.contMDiff (ψ x))
  rw [mextDeriv_eq_extDeriv] at he
  have he' := DFunLike.congr_fun he (fun i => (b i : TangentSpace 𝓘(ℝ, V) x))
  have hm := mpullback_apply (I := 𝓘(ℝ, V)) (I' := I) ψ (mextDeriv φ) x
    (fun i => (b i : TangentSpace 𝓘(ℝ, V) x))
  exact h.symm.trans (hm.symm.trans he')

omit [FiniteDimensional ℝ V] in
theorem parameter_inward (hψ : MDifferentiableAt 𝓘(ℝ, V) I ψ x)
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f (ψ x)) (φ : RoughForm I M ℝ n) :
    inwardCoefficient o f φ (ψ x) * parameterVolume b o ψ x =
      alternatizeUncurryFin ((fderiv ℝ (f ∘ ψ) x).smulRight (parameterPull ψ φ x)) b := by
  let ξ := mextDeriv (RoughForm.ofFunction I f)
  let v := fun i => mfderiv 𝓘(ℝ, V) I ψ x (b i)
  have h := coefficient_apply o (Nat.add_comm 1 n) (ξ.wedge φ) (ψ x) v
  refine h.symm.trans ?_
  have he := mpullback_apply (I := 𝓘(ℝ, V)) (I' := I) ψ (ξ.wedge φ) x
    (fun i => (b (Fin.cast (Nat.add_comm 1 n) i) : TangentSpace 𝓘(ℝ, V) x))
  refine he.symm.trans ?_
  rw [mpullback_wedge,RoughForm.wedge_def,RoughForm.wedgeWith_apply',
    show mpullback 𝓘(ℝ, V) I ψ ξ x = _ from mpullback_mextDeriv_ofFunction_apply hψ hf,
    mextDeriv_ofFunction,mvfderiv_eq_fderiv,alternatizeUncurryFin_smulRight_apply_eq_wedge,
    ContinuousAlternatingMap.wedge_def]
  rfl

theorem parameter_inward_nonneg [NeZero n]
    (hψ : MDifferentiableAt 𝓘(ℝ, V) I ψ x)
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f (ψ x))
    (ho : 0 < parameterVolume b o ψ x) {w : V}
    (hw : fderiv ℝ (f ∘ ψ) x w < 0)
    (ht : ∀ z : Fin n → V, (∀ i, fderiv ℝ (f ∘ ψ) x (z i) = 0) →
      0 ≤ (chartVolume b).curryLeft w z → parameterPull ψ φ x z ≤ 0) :
    0 ≤ inwardCoefficient o f φ (ψ x) := by
  apply nonneg_of_mul_nonneg_left _ ho
  rw [parameter_inward b o hψ hf]
  exact wedge_sign b hw ht

end

end Dar.Forms
