module

public import Dar.FormTopCoefficient
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Geometry.Manifold.Orientation.Sphere

@[expose] public section

/-!
# Integrated flux on a regular superlevel set

The auxiliary flux is the Hodge star of the differential of the
defining function. Its inward coefficient is strictly positive on
every regular level. The only boundary hypothesis on the given form
is a weak sign.
-/

open TauCeti MeasureTheory Bundle Module Metric
open scoped Manifold ContDiff

namespace Dar.Forms

noncomputable section

section General

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  {n : ℕ} (o : TauCeti.Manifold.Orientation I M (Fin (n+1)))

def gradientFlux (f : M → ℝ) : RoughForm I M ℝ n :=
  RoughForm.hodgeStar o (Nat.add_comm 1 n) (mextDeriv (RoughForm.ofFunction I f))

theorem gradientFlux_inward (f : M → ℝ) (x : M) :
    inwardCoefficient o f (gradientFlux o f) x =
      alternatingFormInner (TangentSpace I x) 1 (mextDeriv (RoughForm.ofFunction I f) x)
        (mextDeriv (RoughForm.ofFunction I f) x) := by
  let ξ := mextDeriv (RoughForm.ofFunction I f)
  let := o.fact_finrank_tangentSpace x
  apply smul_left_injective ℝ (riemannianVolumeForm_apply_ne_zero o x)
  ext v
  have he := coefficient_apply o (Nat.add_comm 1 n) (ξ.wedge (gradientFlux o f)) x v
  conv_lhs at he =>
    rw [RoughForm.wedge_def,RoughForm.wedgeWith_apply',← ContinuousAlternatingMap.wedge_def,
      gradientFlux,RoughForm.wedge_hodgeStar_apply]
  simp only [Function.comp_def,finCongr_apply,Fin.cast_cast,Fin.cast_eq_self] at he
  simpa only [ContinuousAlternatingMap.smul_apply,smul_eq_mul] using! he.symm

theorem gradientFlux_pos {f : M → ℝ} {x : M}
    (hr : mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) :
    0 < inwardCoefficient o f (gradientFlux o f) x := by
  rw [gradientFlux_inward]
  exact lt_of_le_of_ne (alternatingFormInner_self_nonneg _)
    (Ne.symm fun h => hr (mextDeriv_ofFunction_apply_eq_zero_iff.mp
      (alternatingFormInner_self_eq_zero.mp h)))

variable [IsContMDiffRiemannianBundle I 1 E (fun x : M => TangentSpace I x)]
  [T2Space M] [CompactSpace M] [BoundarylessManifold I M]
  [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

theorem superlevel_stokes {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f)
    {φ : RoughForm I M ℝ n} (hφ : IsSmoothForm I 1 φ) {t : ℝ}
    (hr : ∀ x, f x = t → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0)
    (hn : ∀ x, f x = t → 0 ≤ inwardCoefficient o f φ x) :
    (∫ x in {x | t < f x}, exteriorCoefficient o φ x ∂riemannianVolume I M) ≤ 0 := by
  have : IsManifold I (1 + 1) M := by norm_num; infer_instance
  let _ : IsContMDiffRiemannianBundle I 0 E (fun x : M => TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := 1) (by simp)
  have hdf : IsSmoothForm I 1 (mextDeriv (RoughForm.ofFunction I f)) :=
    isSmoothForm_mextDeriv (isSmoothForm_ofFunction_iff.mpr hf) (by norm_num)
  have hg : IsSmoothForm I 1 (gradientFlux o f) := hdf.hodgeStar o (Nat.add_comm 1 n)
  have hf' : ContMDiff I 𝓘(ℝ, ℝ) 1 f := hf.of_le (by norm_num)
  exact (levelFlux_of_regular o hf' hφ).superlevel hf'
    (levelFlux_of_regular o hf' hg) hn (fun x hx => gradientFlux_pos o (hr x hx))

end General

section Round

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {n : ℕ} [Fact (finrank ℝ V = n+1+1)]

/-- Stokes' inequality on a regular superlevel of a function on the round sphere. -/
theorem sphere_superlevel_stokes (o : Orientation ℝ V (Fin (n+1+1)))
    {f : sphere (0 : V) 1 → ℝ} (hf : ContMDiff (𝓡 (n+1)) 𝓘(ℝ, ℝ) 2 f)
    {φ : RoughForm (𝓡 (n+1)) (sphere (0 : V) 1) ℝ n} (hφ : IsSmoothForm (𝓡 (n+1)) 1 φ)
    {t : ℝ} (hr : ∀ x, f x = t → mfderiv (𝓡 (n+1)) 𝓘(ℝ, ℝ) f x ≠ 0)
    (hn : ∀ x, f x = t → 0 ≤ inwardCoefficient o.sphereOrientation f φ x) :
    (∫ x in {x | t < f x}, exteriorCoefficient o.sphereOrientation φ x
      ∂riemannianVolume (𝓡 (n+1)) (sphere (0 : V) 1)) ≤ 0 := by
  let _ : IsContMDiffRiemannianBundle (𝓡 (n+1)) 1 (EuclideanSpace ℝ (Fin (n+1)))
      (fun x : sphere (0 : V) 1 => TangentSpace (𝓡 (n+1)) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  exact superlevel_stokes o.sphereOrientation hf hφ hr hn

end Round

end

end Dar.Forms
