module

public import Dar.FormProjectivePatch

@[expose] public section

/-!
# The integral estimate on the sphere

Local expressions of the energy, of its first-order error, and of a
single global flux form suffice. No integration charts for the cut
domain or for its boundary enter the estimate.
-/

open TauCeti MeasureTheory Module Metric Bundle
open scoped Manifold ContDiff RealInnerProductSpace

namespace Dar.Forms.Projective

noncomputable section

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] {n k : ℕ} [NeZero n] [Fact (finrank ℝ W = n+1+1)]

/-- Affine charts for a round sphere of dimension `n+1`. -/
abbrev SpherePatch (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (n : ℕ) [Fact (finrank ℝ W = n+1+1)] :=
  Patch (𝓡 (n+1)) (sphere (0 : W) 1) (EuclideanSpace ℝ (Fin (n+1))) n

abbrev roundMeasure (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] (n : ℕ) [Fact (finrank ℝ W = n+1+1)] :=
  riemannianVolume (𝓡 (n+1)) (sphere (0 : W) 1)

variable (o : Orientation ℝ W (Fin (n+1+1)))
  {f D R : (sphere (0 : W) 1) → ℝ} {t : ℝ} {α : RoughForm (𝓡 (n+1)) (sphere (0 : W) 1) ℝ (k+1)}
  {φ : RoughForm (𝓡 (n+1)) (sphere (0 : W) 1) ℝ n}

/-- The local descriptions are required only on the open superlevel
for the integral and on the level itself for the trace. -/
theorem sphere_estimate (hf : ContMDiff (𝓡 (n+1)) 𝓘(ℝ, ℝ) 2 f)
    (hα : IsSmoothForm (𝓡 (n+1)) 2 α) (hφ : IsSmoothForm (𝓡 (n+1)) 1 φ)
    (hD : IntegrableOn D {u | t < f u} (roundMeasure W n))
    (hR : IntegrableOn R {u | t < f u} (roundMeasure W n))
    (hi : ∀ u, t < f u → ∃ (P : SpherePatch W n) (x : (EuclideanSpace ℝ (Fin (n+1))))
      (A : (EuclideanSpace ℝ (Fin (n+1))) →L[ℝ] (EuclideanSpace ℝ (Fin (n+1)))),
      P.ψ x = u ∧ P.Valid o.sphereOrientation α φ x ∧
      (∀ v w, metric P.F P.B x (A v) (A w) = ⟪v,w⟫) ∧
      D u = P.slope o.sphereOrientation α x ∧ R u = P.error o.sphereOrientation α x A)
    (hb : ∀ u, f u = t → ∃ (P : SpherePatch W n) (x : (EuclideanSpace ℝ (Fin (n+1)))),
      P.ψ x = u ∧ P.Valid o.sphereOrientation α φ x ∧ P.Boundary f α x) :
    (k+1 : ℝ) * (∫ u in {u | t < f u}, D u ∂(roundMeasure W n)) ≤
      ∫ u in {u | t < f u}, R u ∂(roundMeasure W n) := by
  have h (u : (sphere (0 : W) 1)) (hu : f u = t) :
      mfderiv (𝓡 (n+1)) 𝓘(ℝ, ℝ) f u ≠ 0 ∧ 0 ≤ inwardCoefficient o.sphereOrientation f φ u := by
    obtain ⟨P,x,rfl,p,q⟩ := hb u hu
    exact p.boundary hf hα q
  have hs := sphere_superlevel_stokes o hf hφ (t := t)
    (fun u hu => (h u hu).1) (fun u hu => (h u hu).2)
  let _ : IsContMDiffRiemannianBundle (𝓡 (n+1)) 0 (EuclideanSpace ℝ (Fin (n+1)))
      (fun x : (sphere (0 : W) 1) => TangentSpace (𝓡 (n+1)) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  have hc : Continuous (exteriorCoefficient o.sphereOrientation φ) :=
    continuous_coefficient o.sphereOrientation rfl hφ.continuous_mextDeriv
  have he : IntegrableOn (exteriorCoefficient o.sphereOrientation φ) {u | t < f u} (roundMeasure W n) :=
    hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hm : MeasurableSet {u | t < f u} :=
    measurableSet_lt measurable_const hf.continuous.measurable
  have hle := setIntegral_mono_on (hD.const_mul (k+1 : ℝ)) (he.add hR) hm
    (by
      intro u hu
      obtain ⟨P,x,A,rfl,p,hg,hd,hr⟩ := hi u hu
      rw [hd,Pi.add_apply,hr]
      exact p.estimate hα hφ hg)
  simp only [Pi.add_apply] at hle
  rw [integral_const_mul,integral_add he hR] at hle
  exact hle.trans (add_le_of_nonpos_left hs)

end

end Dar.Forms.Projective
