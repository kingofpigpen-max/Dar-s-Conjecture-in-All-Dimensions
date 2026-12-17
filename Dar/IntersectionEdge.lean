module

public import Dar.ParallelOrder
public import Dar.RollingPatch
public import Dar.IntersectionGap

@[expose] public section

/-!
# Area of the exceptional normals of the parallel body

The projection of the joint measure to the normal sphere increases
under addition of a ball. Its mass is continuous at radius zero.
Consequently every set of normals of zero original area has area
tending to zero on the parallel bodies.
-/

open MeasureTheory Set ConvexBody Filter Topology Metric
open scoped RealInnerProductSpace Pointwise ENNReal

namespace Dar.Boundary.Intersection
open Competitor

variable {n : ℕ} {K L C Y : ConvexBody (E n)} {t r β : ℝ} {x y z o : E n} {u v : U n}

/-- The normals inherited from neither body. -/
def edge (K L C : ConvexBody (E n)) : Set (U n) :=
  {u | h C u < h K u} \ sectorL K L C

theorem measurable_edge (K L C : ConvexBody (E n)) : MeasurableSet (edge K L C) :=
  (isOpen_lt (Convex.continuous_innerSupportFun_sphere C)
    (Convex.continuous_innerSupportFun_sphere K)).measurableSet.diff (measurable_sectorL K L C)

variable [NeZero n]

open Perturbed in
theorem edge_null {w ε : ℝ} (P : RegularPair w ε K L) (hn : 2 ≤ n) :
    joint P.C (Prod.fst ⁻¹' edge P.K P.L P.C) = 0 := by
  have hρ : ∀ᵐ z ∂P.ρ, z ∉ Prod.fst ⁻¹' edge P.K P.L P.C := by
    filter_upwards [P.contact_left_bundle hn] with z hz h
    exact h.1.ne (hz.1.2.symm.trans hz.2.2)
  have hξ : ∀ᵐ z ∂P.ξ, z ∉ Prod.fst ⁻¹' edge P.K P.L P.C := by
    filter_upwards [P.contact_right_bundle hn] with z hz h
    exact h.2 ⟨h.1,hz.1.2.symm.trans hz.2.2⟩
  rw [P.split,add_apply,add_eq_zero]
  simpa only [ae_iff,not_not,ofPred_mem_eq] using And.intro hρ hξ

theorem joint_mass (hn : 2 ≤ n) (hi : (interior (C : Set (E n))).Nonempty) :
    (joint C).real univ = ∫ _ : U n, (1:ℝ) ∂areaMeasure (n-1) C := by
  rw [← joint_fst hn hi,integral_const,smul_eq_mul,mul_one,measureReal_def,measureReal_def,
    Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ]

theorem vanishing_area (hn : 2 ≤ n) (hi : (interior (C : Set (E n))).Nonempty)
    {S : Set (U n)} (hS : MeasurableSet S) (hz : joint C (Prod.fst ⁻¹' S) = 0) :
    Tendsto (fun r : ℝ => (joint (C+r • unitBall n)).real (Prod.fst ⁻¹' S))
      (𝓝[>] 0) (𝓝 0) := by
  have hm (r : ℝ) := hi.mono (interior_mono (parallel_subset C r))
  have ht : Tendsto (fun r : ℝ => (joint (C+r • unitBall n)).real univ)
      (𝓝[>] 0) (𝓝 ((joint C).real univ)) := by
    simp only [joint_mass hn hi, joint_mass hn (hm _)]
    apply (continuous_integral_areaMeasure (n-1) ⟨fun _ => 1,continuous_const⟩).continuousAt.tendsto.comp
    have h : Continuous (fun r : ℝ => C+r • unitBall n) := by fun_prop
    have he : C+(0:ℝ) • unitBall n = C := by
      apply ConvexBody.ext
      rw [coe_add,coe_smul,zero_smul_set (unitBall n).nonempty,add_zero]
    simpa only [he] using h.continuousWithinAt (x:=0) (s:=Ioi 0) |>.tendsto
  have hs : MeasurableSet (Prod.fst ⁻¹' S : Set (U n × E n)) := measurable_fst hS
  have hh := ht.sub (tendsto_const_nhds (x:=(joint C).real univ))
  rw [sub_self] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall fun _ => measureReal_nonneg) (Eventually.of_forall fun r => ?_)
  let := joint_finite hn hi
  let := joint_finite hn (hm r)
  have hl := joint_mono hn hi (r • unitBall n) Sᶜ
  rw [Measure.map_apply measurable_fst hS.compl,Measure.map_apply measurable_fst hS.compl,
    preimage_compl] at hl
  have hc := ENNReal.toReal_mono (measure_ne_top _ _) hl
  change (joint C).real (Prod.fst ⁻¹' S)ᶜ ≤ (joint (C+r • unitBall n)).real (Prod.fst ⁻¹' S)ᶜ at hc
  rw [measureReal_compl hs,measureReal_compl hs,
    show (joint C).real (Prod.fst ⁻¹' S) = 0 by rw [measureReal_def,hz,ENNReal.toReal_zero]] at hc
  linarith

end Dar.Boundary.Intersection
