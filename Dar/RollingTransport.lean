module

public import Dar.RollingShape

@[expose] public section

/-!
# Transport of the shape operator along the normal

Differentiating invariance of the unit normal under an offset gives
the parallel-surface formula without a choice of principal directions.
-/

open Set ConvexBody Filter Topology
open scoped RealInnerProductSpace Pointwise
namespace Dar.Boundary
open Competitor

variable {n : ℕ} {Y : ConvexBody (E n)} {x : E n} {s t : ℝ}

theorem coreDist_offset (hx : 0 < coreDist Y x) (ht : 0 < coreDist Y x + t) :
    coreDist Y (x+t • gauss Y x) = coreDist Y x + t := by
  have h := coreDist_ray (gauss_bundle hx) ht.le
  change coreDist Y (nearest Y x + (coreDist Y x + t) • gauss Y x) = _ at h
  rw [add_smul,←add_assoc,gauss_decomp] at h
  exact h

theorem gauss_offset (hx : 0 < coreDist Y x) (ht : 0 < coreDist Y x + t) :
    gauss Y (x+t • gauss Y x) = gauss Y x := by
  have h := gauss_ray (gauss_bundle hx) ht
  change gauss Y (nearest Y x + (coreDist Y x + t) • gauss Y x) = gauss Y x at h
  rw [add_smul,←add_assoc,gauss_decomp] at h
  exact h

theorem differentiable_gauss_offset (hx : 0 < coreDist Y x) (ht : 0 < coreDist Y x + t) :
    DifferentiableAt ℝ (gauss Y) x ↔ DifferentiableAt ℝ (gauss Y) (x+t • gauss Y x) := by
  have h := differentiable_gauss_ray (gauss_bundle hx) hx ht
  change DifferentiableAt ℝ (gauss Y) (nearest Y x + coreDist Y x • gauss Y x) ↔
    DifferentiableAt ℝ (gauss Y) (nearest Y x + (coreDist Y x + t) • gauss Y x) at h
  rw [add_smul,←add_assoc,gauss_decomp] at h
  exact h

theorem shape_transport (hx : 0 < coreDist Y x) (hd : DifferentiableAt ℝ (gauss Y) x)
    (ht : 0 < coreDist Y x + t) :
    (shape Y (x+t • gauss Y x)).comp (ContinuousLinearMap.id ℝ (E n) + t • shape Y x) =
      shape Y x := by
  let F := fun z => z+t • gauss Y z
  have hf : HasFDerivAt F (ContinuousLinearMap.id ℝ (E n) + t • shape Y x) x :=
    (hasFDerivAt_id x).fun_add (hd.hasFDerivAt.fun_const_smul t)
  have hD : HasFDerivAt (gauss Y) (shape Y (F x)) (F x) :=
    ((differentiable_gauss_offset hx ht).mp hd).hasFDerivAt
  apply (hD.comp _ hf).unique
  apply hd.hasFDerivAt.congr_of_eventuallyEq
  filter_upwards [(coreDist_continuous Y).continuousAt.eventually_const_lt hx,
    ((coreDist_continuous Y).add continuous_const).continuousAt.eventually_const_lt ht] with z hz hz'
  exact gauss_offset hz hz'

theorem shape_transport_bound (hx : 0 < coreDist Y x) (hd : DifferentiableAt ℝ (gauss Y) x)
    (ht : 0 ≤ t) :
    ‖shape Y (x+t • gauss Y x) - shape Y x‖ ≤ t * ((coreDist Y x)⁻¹ * (coreDist Y x)⁻¹) := by
  have hp := add_pos_of_pos_of_nonneg hx ht
  have heq : shape Y (x+t • gauss Y x) - shape Y x =
      -(t • (shape Y (x+t • gauss Y x)).comp (shape Y x)) := by
    have h := shape_transport hx hd hp
    ext v : 1
    have h' := DFunLike.congr_fun h v
    change shape Y (x+t • gauss Y x) (v+t • shape Y x v) = shape Y x v at h'
    rw [map_add,map_smul] at h'
    change shape Y (x+t • gauss Y x) v - shape Y x v =
      -(t • shape Y (x+t • gauss Y x) (shape Y x v))
    conv_lhs => rw [←h']
    exact sub_add_cancel_left _ _
  have h₁ : ‖shape Y (x+t • gauss Y x)‖ ≤ (coreDist Y x)⁻¹ := by
    have he := coreDist_offset hx hp
    have h := shape_norm_le (show 0 < coreDist Y (x+t • gauss Y x) by rwa [he])
      ((differentiable_gauss_offset hx hp).mp hd)
    rw [he] at h
    exact h.trans (inv_anti₀ hx (le_add_of_nonneg_right ht))
  rw [heq,norm_neg,norm_smul,Real.norm_of_nonneg ht]
  exact mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul h₁ (shape_norm_le hx hd) (norm_nonneg _) (inv_pos.mpr hx).le)) ht

theorem tendsto_shape_offset (hx : 0 < coreDist Y x) (hd : DifferentiableAt ℝ (gauss Y) x) :
    Tendsto (fun t : ℝ => shape Y (x+t • gauss Y x)) (𝓝[>] 0) (𝓝 (shape Y x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (eventually_mem_nhdsWithin.mono fun _ ht => shape_transport_bound hx hd (le_of_lt ht))
  simpa only [zero_mul] using
    (show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).mul_const
        ((coreDist Y x)⁻¹ * (coreDist Y x)⁻¹)

end Dar.Boundary
