module

public import Dar.BoundaryInequality

@[expose] public section

/-!
# Lifting the two contact measures to the boundary

The relative densities on the normal sphere lift by the first
projection. The boundary inequality itself holds for every lift,
so these particular densities entail no restriction on its use.
-/

open MeasureTheory Set Metric ConvexBody Filter Topology
open scoped RealInnerProductSpace Pointwise ENNReal

namespace Dar.Boundary
open Competitor Cut Perturbed

variable {n : ℕ} {K L C : ConvexBody (E n)} {F G : U n × E n → ℝ}
    {μ ν : Measure (U n)}

variable [NeZero n] {ρ ξ : Measure (U n × E n)}

omit [NeZero n] in
private theorem map_density (ρ : Measure (U n × E n)) (f : U n → ℝ≥0∞)
    (hf : Measurable f) :
    (ρ.withDensity (f ∘ Prod.fst)).map Prod.fst =
      (ρ.map Prod.fst).withDensity f := by
  ext s hs
  rw [Measure.map_apply measurable_fst hs,withDensity_apply _ (measurable_fst hs),
    withDensity_apply _ hs,Measure.restrict_map measurable_fst hs,lintegral_map hf measurable_fst]
  rfl

theorem exists_shares (hn : 2 ≤ n) (hc : Contacts K L C μ ν) :
    ∃ ρ ξ : Measure (U n × E n), joint C = ρ + ξ ∧ ρ.map Prod.fst = μ ∧ ξ.map Prod.fst = ν := by
  have := hc.finite
  have := hc.symm.finite
  have hi : (interior (C : Set (E n))).Nonempty := ⟨0,hc.inside⟩
  let S := (joint C).map Prod.fst
  have he : S = μ + ν := by
    rw [show S = areaMeasure (n-1) C from joint_fst hn hi, ←
      Convex.lpSurfaceAreaMeasure_one_eq_areaMeasure (by omega) C hc.inside]
    exact hc.split
  have : IsFiniteMeasure S := he.symm ▸ (inferInstance : IsFiniteMeasure (μ+ν))
  have : μ.HaveLebesgueDecomposition S := Measure.haveLebesgueDecomposition_of_finiteMeasure
  have : ν.HaveLebesgueDecomposition S := Measure.haveLebesgueDecomposition_of_finiteMeasure
  let f := μ.rnDeriv S
  let g := ν.rnDeriv S
  have hf : Measurable f := Measure.measurable_rnDeriv _ _
  have hg : Measurable g := Measure.measurable_rnDeriv _ _
  refine ⟨(joint C).withDensity (f ∘ Prod.fst),(joint C).withDensity (g ∘ Prod.fst),?_,?_,?_⟩
  · have hh : f + g =ᵐ[S] (1 : U n → ℝ≥0∞) :=
      (Measure.rnDeriv_add' μ ν S).symm.trans (by rw [← he]; exact Measure.rnDeriv_self S)
    have hh' : (f ∘ Prod.fst) + (g ∘ Prod.fst) =ᵐ[joint C] (1 : U n × E n → ℝ≥0∞) :=
      ae_of_ae_map measurable_fst.aemeasurable hh
    rw [← withDensity_add_left (hf.comp measurable_fst),withDensity_congr_ae hh',withDensity_one]
  · rw [map_density _ _ hf]
    exact Measure.withDensity_rnDeriv_eq μ S
      (Measure.absolutelyContinuous_of_le ((Measure.le_add_right le_rfl).trans_eq he.symm))
  · rw [map_density _ _ hg]
    exact Measure.withDensity_rnDeriv_eq ν S
      (Measure.absolutelyContinuous_of_le ((Measure.le_add_left le_rfl).trans_eq he.symm))

end Dar.Boundary
