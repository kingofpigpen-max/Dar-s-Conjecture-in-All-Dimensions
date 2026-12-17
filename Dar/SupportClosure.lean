module

public import Dar.MixedAreaBound
public import Dar.MixedLocal

@[expose] public section

/-!
# The support of the contact measures

On the open complement of the closure of the strict inequality set
the support functions agree. Locality therefore makes the two area
measures equal there. Strict domination forces their common value to
vanish, which also excludes this open set from the contact supports.
-/

open MeasureTheory Set
open scoped Topology Pointwise

namespace Dar
open Competitor

variable {j : ℕ} {C K L : ConvexBody (E (j+1))}

/-- Strict domination of the area measure forces all of its support
into the closure of the strict inequality set. -/
theorem area_support_closure (hC : 0 ∈ interior (C : Set (E (j+1))))
    (hi : (C : Set (E (j+1))) ⊆ K)
    {r : ℝ} (hr : 1 < r) (hb : ENNReal.ofReal r • area C ≤ area K) :
    (area C).support ⊆ closure {u : U (j+1) | h C u < h K u} := by
  let V := {u : U (j+1) | h C u < h K u}
  let O := (closure V)ᶜ
  have ho : IsOpen O := isClosed_closure.isOpen_compl
  have he : EqOn (h C) (h K) O := by
    intro u hu
    have hh : h C u ≤ h K u := ConvexBody.innerSupportFun_le_iff.mpr fun x hx =>
      K.inner_le_innerSupportFun _ (hi hx)
    exact le_antisymm hh (le_of_not_gt (fun hlt => hu (subset_closure hlt)))
  have hl := area_local hC (interior_mono hi hC) ho he
  have hx : area C O = area K O := by
    rw [← Measure.restrict_apply_univ O, ← Measure.restrict_apply_univ (μ := area K) O, hl]
  have : IsFiniteMeasure (area C) := Convex.isFiniteMeasure_lpSurfaceAreaMeasure 1 C
  intro u hu
  by_contra hnot
  have hp := (Measure.mem_support_iff_forall u).mp hu _ (ho.mem_nhds hnot)
  have ht := measure_ne_top (area C) O
  have hpos := ENNReal.toReal_pos hp.ne' ht
  have hm := hb O
  rw [← hx, smul_apply, smul_eq_mul] at hm
  have hm' := ENNReal.toReal_mono ht hm
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (zero_le_one.trans hr.le)] at hm'
  exact (not_lt_of_ge hm') (lt_mul_of_one_lt_left hpos hr)

/-- Both contact supports meet only limiting directions of strict
separation from the other summand. -/
theorem Competitor.Position.support_closure {w : ℝ} {P : Bodies (j+1)}
    {μ ν : Measure (U (j+1))} (pos : Position P K L C)
    (hj : 1 ≤ j) (hw : 1/2 < w) (hw' : w < 1)
    (hp : (model.data w).Minimizer w (j+1) P) (hd : (model.data w).D (j+1) < 1)
    (hc : Contacts K L C μ ν) :
    μ.support ⊆ closure {u : U (j+1) | h C u < h L u} ∧
    ν.support ⊆ closure {u : U (j+1) | h C u < h K u} := by
  obtain ⟨r, hr, ha, hb, _⟩ := pos.mixed_area_comparison hj hw hw' hp hd
  have hr' : 1 < r^j := one_lt_pow₀ hr (by omega)
  have hμ : μ ≤ area C := hc.split.symm ▸ Measure.le_add_right le_rfl
  have hν : ν ≤ area C := hc.split.symm ▸ Measure.le_add_left le_rfl
  exact ⟨(Measure.support_mono hμ).trans
    (area_support_closure pos.inside (pos.inter.subset.trans inter_subset_right) hr' hb),
    (Measure.support_mono hν).trans
    (area_support_closure pos.inside (pos.inter.subset.trans inter_subset_left) hr' ha)⟩

end Dar
