module

public import Dar.RollingNormal
public import Dar.PolarSector

@[expose] public section

/-!
# Transferring exceptional sets from normal rays to a parallel surface

The map below sends the open ray at a support point y in direction u
to the open ray from a through y + s u. It is Lipschitz on bounded
shells. This transfers ambient null sets to null cones without a
change of variables on the parallel surface.
-/

open MeasureTheory Metric Set Convex ConvexBody Filter Topology
open scoped Pointwise NNReal ENNReal RealInnerProductSpace

namespace Dar.Boundary
open Competitor

variable {n : ℕ} {Y : ConvexBody (E n)} {s : ℝ}


noncomputable def coneMap (Y : ConvexBody (E n)) (s : ℝ) (a x : E n) : E n :=
  ‖x - nearest Y x‖ • (nearest Y x - a) + s • (x - nearest Y x)

private theorem coneMap_lip (Y : ConvexBody (E n)) (s : ℝ) (a : E n)
    (b : ℝ≥0) {D : Set (E n)} (hD : ∀ x ∈ D, ‖x - nearest Y x‖ ≤ b) :
    ∃ C, LipschitzOnWith C (coneMap Y s a) D := by
  obtain ⟨M,hM⟩ := Y.isCompact.exists_bound_of_continuousOn
    (show Continuous (fun x : E n => x - a) by fun_prop).continuousOn
  refine ⟨b + ‖M‖₊ + ‖s‖₊,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx y hy
  have hp := (nearest_lipschitz Y).dist_le_mul x y
  have hr := (residual_lipschitz Y).dist_le_mul x y
  rw [NNReal.coe_one,one_mul,dist_eq_norm] at hp hr
  have hN' := (abs_norm_sub_norm_le (x - nearest Y x) (y - nearest Y y)).trans hr
  have hM' := (hM (nearest Y y) (nearest_mem Y y)).trans (le_abs_self M)
  rw [coneMap,coneMap,dist_eq_norm,add_sub_add_comm,← smul_sub,NNReal.coe_add,
    NNReal.coe_add,coe_nnNorm,coe_nnNorm,add_mul,add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [← sub_add_sub_cancel _ (‖x - nearest Y x‖ • (nearest Y y - a)),
      ← smul_sub,← sub_smul,sub_sub_sub_cancel_right]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_norm,norm_smul,Real.norm_eq_abs,mul_comm ‖M‖]
    exact add_le_add (mul_le_mul (hD x hx) hp (norm_nonneg _) b.coe_nonneg)
      (mul_le_mul hN' hM' (norm_nonneg _) dist_nonneg)
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_left hr (norm_nonneg _)

theorem coneMap_null (Y : ConvexBody (E n)) (s : ℝ) (a : E n)
    {D : Set (E n)} (h : volume D = 0) : volume (coneMap Y s a '' D) = 0 := by
  let B (i : ℕ) := {x ∈ D | ‖x - nearest Y x‖ ≤ (i : ℝ)}
  have he : D = ⋃ i, B i := by
    ext x
    simp only [mem_iUnion,B,mem_ofPred_eq]
    exact ⟨fun hx => (exists_nat_ge ‖x - nearest Y x‖).imp fun _ hi => ⟨hx,hi⟩,
      fun ⟨_,hx,_⟩ => hx⟩
  rw [he,image_iUnion]
  apply measure_iUnion_null
  intro i
  obtain ⟨_,hf⟩ := coneMap_lip Y s a i (D := B i) (fun x hx => by simpa using hx.2)
  exact hf.addHaar_image_eq_zero volume volume le_rfl
    (measure_mono_null (fun _ hx => hx.1) h)

end Dar.Boundary
