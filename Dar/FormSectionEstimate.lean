module

public import Dar.FormSectionGlue

@[expose] public section

/-!
# The spherical estimate in compatible affine sections

There is no global flux among the hypotheses. The transition
law builds it from the form itself. Each integral can be computed
using a different choice of local frame at each point.
-/

open TauCeti MeasureTheory Module Metric Bundle
open scoped Manifold ContDiff RealInnerProductSpace

namespace Dar.Forms.Projective

noncomputable section

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] {n k : ℕ} [NeZero n] [Fact (finrank ℝ W = n+1+1)]

abbrev SphereSection (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (n : ℕ) [Fact (finrank ℝ W = n+1+1)] :=
  Section (𝓡 (n+1)) (sphere (0 : W) 1) (EuclideanSpace ℝ (Fin (n+1))) n

variable {ι : Type*} (o : Orientation ℝ W (Fin (n+1+1))) (S : ι → SphereSection W n)
  {f D R : sphere (0 : W) 1 → ℝ} {t : ℝ}
  {α : RoughForm (𝓡 (n+1)) (sphere (0 : W) 1) ℝ (k+1)}

theorem sphere_estimate_sections (hf : ContMDiff (𝓡 (n+1)) 𝓘(ℝ, ℝ) 2 f)
    (ht : 0 < t) (hα : IsSmoothForm (𝓡 (n+1)) 2 α)
    (hc : ∀ u, 0 < f u → ∃ i, u ∈ (S i).U)
    (he : ∀ i j u, u ∈ (S i).U → u ∈ (S j).U → (S i).Compatible (S j) u)
    (ho : ∀ i u, u ∈ (S i).U → 0 < (S i).P.jacobian o.sphereOrientation ((S i).σ u))
    (hD : IntegrableOn D {u | t < f u} (roundMeasure W n))
    (hR : IntegrableOn R {u | t < f u} (roundMeasure W n))
    (hi : ∀ u, t < f u → ∃ (i : ι)
      (A : EuclideanSpace ℝ (Fin (n+1)) →L[ℝ] EuclideanSpace ℝ (Fin (n+1))),
      u ∈ (S i).U ∧
      (∀ v w, metric (S i).P.F (S i).P.B ((S i).σ u) (A v) (A w) = ⟪v,w⟫) ∧
      D u = (S i).P.slope o.sphereOrientation α ((S i).σ u) ∧
      R u = (S i).P.error o.sphereOrientation α ((S i).σ u) A)
    (hb : ∀ u, f u = t → ∃ i, u ∈ (S i).U ∧ (S i).P.Boundary f α ((S i).σ u)) :
    (k+1 : ℝ) * (∫ u in {u | t < f u}, D u ∂(roundMeasure W n)) ≤
      ∫ u in {u | t < f u}, R u ∂(roundMeasure W n) := by
  obtain ⟨Φ,hΦ,hg⟩ := Section.glue S (hf.of_le (by norm_num)) ht hα hc he
  have valid (i : ι) (u : sphere (0 : W) 1) (hu : u ∈ (S i).U) (htu : t ≤ f u) :
      (S i).P.Valid o.sphereOrientation α Φ ((S i).σ u) :=
    ⟨ho i u hu,(S i).defining u hu,(S i).positive u hu,(S i).support u hu,
      (S i).convex u hu,hg i u hu htu⟩
  refine sphere_estimate o hf hα hΦ hD hR ?_ ?_
  · intro u hu
    obtain ⟨i,A,hm,hA,hd,hr⟩ := hi u hu
    exact ⟨(S i).P,(S i).σ u,A,(S i).right u hm,valid i u hm hu.le,hA,hd,hr⟩
  · intro u hu
    obtain ⟨i,hm,hb'⟩ := hb u hu
    exact ⟨(S i).P,(S i).σ u,(S i).right u hm,valid i u hm hu.ge,hb'⟩

end

end Dar.Forms.Projective
