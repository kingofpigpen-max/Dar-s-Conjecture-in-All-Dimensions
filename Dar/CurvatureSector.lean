module

public import Dar.CurvatureUpper
public import Dar.MeanComparison

@[expose] public section

/-!
# The strict contact sector

On the sector where only the second summand supports the intersection,
the lifted contact measure is the boundary area of the second summand
inside the first. The equality of the measures transfers to all
exterior degrees without a choice of representatives of the densities.
-/

open MeasureTheory Set ConvexBody
open scoped Pointwise RealInnerProductSpace

namespace Dar

theorem Over.restrict {I J V : Type*} [MeasurableSpace I] [MeasurableSpace J]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {η : Measure J} {μ : Measure I} {π : I → J} {A : I → V} {X : J → V}
    (h : Over η μ π A X) (hπ : Measurable π) {S : Set J} (hS : MeasurableSet S) :
    Over η (μ.restrict (π ⁻¹' S)) π A (S.indicator X) := by
  refine ⟨h.source.integrableOn,h.target.indicator hS,?_⟩
  intro s hs
  rw [integral_indicator hS,Measure.restrict_restrict hS,Measure.restrict_restrict (hπ hs),
    inter_comm S s,h.sets (s ∩ S) (hs.inter hS),preimage_inter]

namespace Boundary.RegularPair
open Competitor Perturbed

variable {n k : ℕ} [NeZero n] {w ε : ℝ} {K₀ L₀ K L : ConvexBody (E n)}
  {s t : ℝ} (P : RegularPair w ε K₀ L₀)
  {η : Measure (U n)} [IsFiniteMeasure η] {X Y W H : U n → CurvatureOp n k}

noncomputable def interiorArea : Measure (U n × E n) :=
  (joint P.L).restrict (Prod.snd ⁻¹' interior (P.K : Set (E n)))

theorem curvature_sector_upper (hn : 2 ≤ n) (hw : 1/2 < w) (hw' : w < 1) (hε : 0 < ε)
    (hs : 0 < s) (he : P.K = K+s • unitBall n)
    (ht : 0 < t) (hf : P.L = L+t • unitBall n)
    (hL : (joint P.L).map Prod.fst ≪ η)
    (hZ : (joint (Z ε (P.K+P.L))).map Prod.fst ≪ η)
    (hx : Density η (joint P.K) (fun z => curvature K k z.2) X)
    (hy : Density η (joint P.L) (fun z => curvature L k z.2) Y)
    (hu : Density η P.interiorArea (fun z => curvature L k z.2) W)
    (hh : Density η (joint (Z ε (P.K+P.L))) (fun z => curvature (P.K+P.L) k z.2) H) :
    ∀ᵐ u ∂η, u ∈ sectorL P.K P.L P.C →
      ((P.alpha / volume.real (P.L : Set (E n))) • (Y u).toLinearMap -
        P.delta • (W u).toLinearMap).IsPositive ∧
      ∀ x : Blade n k, (volume.real (Z ε (P.K+P.L) : Set (E n)))⁻¹ * ⟪H u x,x⟫ ≤
        (c w)^k * GeometricMean.mean (1-w)
          (fun y => P.alpha / volume.real (P.K : Set (E n)) * ⟪X u y,y⟫)
          (fun y => P.alpha / volume.real (P.L : Set (E n)) * ⟪Y u y,y⟫ -
            P.delta * ⟪W u y,y⟫) x := by
  let : Nonempty (U n × E n) := P.nonemptyIndex.map P.label
  have := joint_finite hn ⟨0,P.originL⟩
  have := isFiniteMeasure_of_le _ (P.contact_le_right hn)
  have hac := (Measure.absolutelyContinuous_of_le
    (Measure.map_mono (P.contact_le_right hn) measurable_fst)).trans hL
  obtain ⟨R,hR⟩ := Over.exists_density measurable_fst hac
    (hy.source.mono_measure (P.contact_le_right hn))
  have hR' := hR.restrict measurable_fst (measurable_sectorL P.K P.L P.C)
  rw [P.contact_full hn hw hw' hε] at hR'
  filter_upwards [hu.unique hR',P.curvature_upper hn hw hw' hε hs he ht hf hL hZ hx hy hR hh]
    with u hu' hz huv
  rw [hu',indicator_of_mem huv]
  exact hz

end Boundary.RegularPair
end Dar
