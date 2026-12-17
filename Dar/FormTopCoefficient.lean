module

public import Dar.FormCutoffStokes
public import TauCeti.Geometry.Manifold.Riemannian.HodgeStar

@[expose] public section

/-!
# Coefficients of top forms

The Hodge star reads off the scalar coefficient in the Riemannian
volume. Thus every continuously differentiable flux determines the
two continuous coefficients in the scalar balance law.
-/

open TauCeti MeasureTheory Bundle Module
open scoped Manifold ContDiff

namespace Dar.Forms

noncomputable section

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] {k m n : ℕ}

def volumeCoefficient (o : TauCeti.Manifold.Orientation I M (Fin m))
    (e : k = m) (φ : RoughForm I M ℝ k) (x : M) : ℝ :=
  RoughForm.hodgeStar o ((Nat.add_zero k).trans e) φ x 0

theorem coefficient_apply (o : TauCeti.Manifold.Orientation I M (Fin m))
    (e : k = m) (φ : RoughForm I M ℝ k) (x : M) (v : Fin m → TangentSpace I x) :
    φ x (v ∘ Fin.cast e) = volumeCoefficient o e φ x * riemannianVolumeForm o x v := by
  subst k
  let := o.fact_finrank_tangentSpace x
  have he : φ x = volumeCoefficient o rfl φ x • riemannianVolumeForm o x := by
    apply ((o.orientationAt x).formHodgeStar
      ((Nat.add_zero m).trans (o.fact_finrank_tangentSpace x).out.symm)).injective
    rw [map_smul,riemannianVolumeForm_def,Orientation.formHodgeStar_volumeFormL]
    ext z
    have hz : z = 0 := Subsingleton.elim _ _
    rw [hz,ContinuousAlternatingMap.smul_apply,smul_eq_mul]
    simp [volumeCoefficient]
  simpa only [Function.comp_def,Fin.cast_eq_self,ContinuousAlternatingMap.smul_apply,
    smul_eq_mul] using! DFunLike.congr_fun he v

variable [IsContMDiffRiemannianBundle I 0 E (fun x : M => TangentSpace I x)]

theorem continuous_coefficient (o : TauCeti.Manifold.Orientation I M (Fin m))
    (e : k = m) {φ : RoughForm I M ℝ k} (hφ : IsSmoothForm I 0 φ) :
    Continuous (volumeCoefficient o e φ) := by
  have : IsManifold I (0 + 1) M := by simpa using (inferInstance : IsManifold I 1 M)
  have h := hφ.hodgeStar o ((Nat.add_zero k).trans e)
  rw [RoughForm.eq_ofFunction (RoughForm.hodgeStar o ((Nat.add_zero k).trans e) φ),
    isSmoothForm_ofFunction_iff] at h
  exact h.continuous

variable (o : TauCeti.Manifold.Orientation I M (Fin (n+1)))

def exteriorCoefficient (φ : RoughForm I M ℝ n) : M → ℝ :=
  volumeCoefficient o rfl (mextDeriv φ)

def inwardCoefficient (f : M → ℝ) (φ : RoughForm I M ℝ n) : M → ℝ :=
  volumeCoefficient o (Nat.add_comm 1 n) ((mextDeriv (RoughForm.ofFunction I f)).wedge φ)

theorem levelFlux_of_regular {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f)
    {φ : RoughForm I M ℝ n} (hφ : IsSmoothForm I 1 φ) :
    LevelFlux o f φ (exteriorCoefficient o φ) (inwardCoefficient o f φ) := by
  refine ⟨hφ,continuous_coefficient o rfl hφ.continuous_mextDeriv,
    continuous_coefficient o _ ?_,?_,?_⟩
  · exact (isSmoothForm_ofFunction_iff.mpr hf).continuous_mextDeriv.wedge
      (hφ.of_le (by simp))
  · intro x
    ext v
    exact coefficient_apply o rfl (mextDeriv φ) x v
  · intro x v
    exact coefficient_apply o (Nat.add_comm 1 n) _ x v

end

end Dar.Forms
