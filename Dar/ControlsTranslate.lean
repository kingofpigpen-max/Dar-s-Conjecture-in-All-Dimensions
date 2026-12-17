module

public import Dar.CurvatureShift
public import Dar.CurvatureLower

@[expose] public section

/-!
# Translation of the first curvature bounds

Translating the point in the normal bundle leaves its normal
unchanged. Applied to a body and its parallel core, the same
translation preserves each exterior curvature density.
-/

open MeasureTheory Set ConvexBody
open scoped Pointwise RealInnerProductSpace ENNReal

namespace Dar.Boundary
open Competitor

variable {n k : ℕ} [NeZero n] {K L A B : ConvexBody (E n)} {d : ℝ}

theorem map_joint_shift (hn : 2 ≤ n) (hi : (interior (K : Set (E n))).Nonempty) (a : E n) :
    (joint K).map (fun z => (z.1,a+z.2)) = joint (a +ᵥ K) := by
  have hj : (interior (↑(a +ᵥ K) : Set (E n))).Nonempty := by
    rw [coe_vadd,interior_vadd]
    exact hi.image _
  have hm := ae_pair hn hj
  rw [← (surf_shift K a).map_eq] at hm
  have hf : Measurable (fun z : U n × E n => (z.1,a+z.2)) := by fun_prop
  rw [joint,joint,← (surf_shift K a).map_eq,
    hf.aemeasurable.map_map_of_aemeasurable (ae_pair hn hi),
    hm.map_map_of_aemeasurable (surf_shift K a).measurable.aemeasurable]
  apply Measure.map_congr
  filter_upwards [ae_shift hn hi a] with x hx
  exact Prod.ext hx.symm rfl

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 600000 in
theorem unshift_density (hn : 2 ≤ n) (hi : (interior (K : Set (E n))).Nonempty)
    {η : Measure (U n)} {X : U n → CurvatureOp n k} {a : E n}
    (hx : CurvatureDensity η (a +ᵥ K) (a +ᵥ A) k X) : CurvatureDensity η K A k X := by
  have hf : Measurable (fun z : U n × E n => (z.1,a+z.2)) := by fun_prop
  have he := hx.pull measurable_fst hf zero_le_one
    (ν := joint K) (by rw [map_joint_shift hn hi,ENNReal.ofReal_one,one_smul])
  simpa only [CurvatureDensity,Density,Function.comp_def,one_smul,curvature,shape_vadd] using! he

theorem Controls.translate (h : Controls K L A B d) (hn : 2 ≤ n)
    (hi : (interior (K : Set (E n))).Nonempty) (hj : (interior (L : Set (E n))).Nonempty)
    (a b : E n) :
    Controls (a +ᵥ K) (b +ᵥ L) (a +ᵥ A) (b +ᵥ B) d := by
  obtain ⟨s,t,hs,ht,hh⟩ := h
  refine ⟨s,t,hs,ht,?_⟩
  intro η _ X Y H hx hy hz
  rw [body_vadd_sum,body_vadd_left] at hz
  have hiZ : (interior (↑(K+L+d • unitBall n) : Set (E n))).Nonempty := by
    apply Set.Nonempty.mono (interior_mono (parallel_subset (K+L) d))
    rw [coe_add]
    exact (hi.add L.nonempty).mono
      (interior_maximal (add_subset_add interior_subset Subset.rfl) isOpen_interior.add_right)
  rw [body_vadd_sum,body_vadd_left,coe_vadd,Measure.real,measure_vadd]
  exact hh (unshift_density hn hi hx) (unshift_density hn hj hy) (unshift_density hn hiZ hz)

end Dar.Boundary
