module

public import Dar.BoundaryLocal

@[expose] public section

/-!
# The displacement integral on a cut piece

Use the given majorant on the inherited boundary and the displacement
of the cutting plane on the new face.
-/

open MeasureTheory Set Metric ConvexBody Convex TauCeti Filter Topology
open scoped RealInnerProductSpace Pointwise ENNReal

namespace Dar.Boundary
open Competitor

variable {n : ℕ} [NeZero n] {K L : ConvexBody (E n)}

open Cut Perturbed
variable {W : ConvexBody (E n)} {δ : ℝ} {f : U n × E n → ℝ}

theorem piece_bound {A V : ConvexBody (E n)} (hn : 2 ≤ n)
    (hA : (interior (A : Set (E n))).Nonempty) (u : U n)
    (hV : (V : Set (E n)) ⊆ W) (hle : inherited A u ≤ joint K)
    (hs : h A =ᵐ[old A u] h K) (hp : LocalBound A V δ)
    (hf : Integrable f (joint K)) (hm : Major K W δ f) :
    (n:ℝ) * volume.real (A : Set (E n)) * (v V / v A - 1) ≤
      (∫ z, f z ∂inherited A u) + (areaMeasure (n-1) A).real {u} * (h V u - h A u) := by
  classical
  let D : Set (U n × E n) := Prod.fst ⁻¹' ({u} : Set (U n))
  let m := (joint A).restrict D
  let d := h V u - h A u
  let g : U n × E n → ℝ := fun z => if z.1 = u then d else f z
  have := joint_finite hn hA
  have hd : MeasurableSet D := measurable_fst (measurableSet_singleton _)
  have he : joint A = inherited A u + m :=
    (Measure.restrict_compl_add_restrict hd).symm
  have hg : g =ᵐ[inherited A u] f := by
    filter_upwards [ae_restrict_mem (μ := joint A) hd.compl] with z hz
    exact ite_eq_right (show z.1 ≠ u from hz)
  have hd' : g =ᵐ[m] fun _ => d := by
    filter_upwards [ae_restrict_mem (μ := joint A) hd] with z hz
    exact ite_eq_left (show z.1 = u from hz)
  have hi := (hf.mono_measure hle).congr hg.symm
  have hi' : Integrable g m := (integrable_const d).congr hd'.symm
  have hmaj : Major A V δ g := by
    rw [Major,he,ae_add_measure_iff]
    constructor
    · rw [← inherited_fst hn hA] at hs
      filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hs,hg,
        (ae_mono hle) hm] with z hz hgz hmz
      intro y hy hy'
      rw [hgz,show h A z.1 = h K z.1 from hz]
      exact hmz y (hV hy) hy'
    · filter_upwards [ae_restrict_mem (μ := joint A) hd,hd'] with z hz hg'
      intro y hy _
      rw [hg',show z.1 = u from hz]
      exact sub_le_sub (V.inner_le_innerSupportFun u.val hy) le_rfl
  have hme : m.real univ = (areaMeasure (n-1) A).real {u} := by
    rw [measureReal_def,measureReal_def,← joint_fst hn hA,Measure.map_apply
      measurable_fst (measurableSet_singleton _),Measure.restrict_apply_univ]
  have hgi : Integrable g (joint A) := by rw [he]; exact integrable_add_measure.mpr ⟨hi,hi'⟩
  apply le_trans (hp g hgi hmaj)
  rw [he,integral_add_measure hi hi',integral_congr_ae hg,integral_congr_ae hd',
    integral_const,hme,smul_eq_mul]

end Dar.Boundary
