module

public import Dar.CurvatureLower
public import Dar.ScaleContacts

@[expose] public section

open Set MeasureTheory ConvexBody Filter Topology
open scoped Pointwise RealInnerProductSpace ENNReal NNReal

namespace Dar.Boundary
open Competitor

variable {n k r : ℕ} {c d : ℝ} {K Y : ConvexBody (E n)}

/-!
# Homogeneity of the shape operator and its exterior powers
-/

theorem nearest_dilate (hc : 0 < c) (Y : ConvexBody (E n)) (x : E n) :
    nearest (c • Y) (c • x) = c • nearest Y x := by
  apply nearest_eq_of_support
  · exact ⟨_,nearest_mem Y x,rfl⟩
  intro z hz
  change z ∈ (↑(c • Y) : Set (E n)) at hz
  rw [coe_smul] at hz
  obtain ⟨y,hy,rfl⟩ := hz
  change ⟪c • x - c • nearest Y x,c • y - c • nearest Y x⟫ ≤ 0
  rw [← smul_sub,← smul_sub,real_inner_smul_left,real_inner_smul_right]
  exact mul_nonpos_of_nonneg_of_nonpos hc.le
    (mul_nonpos_of_nonneg_of_nonpos hc.le (nearest_support Y x y hy))

theorem shape_dilate (hc : 0 < c) (Y : ConvexBody (E n)) (x : E n) :
    shape (c • Y) (c • x) = c⁻¹ • shape Y x := by
  have he : (fun z => gauss (c • Y) (c • z)) = gauss Y := by
    funext z
    rw [gauss,gauss,nearest_dilate hc,← smul_sub,NormedSpace.normalize_smul_of_pos hc]
  rw [shape,shape,← he,fderiv_comp_smul,inv_smul_smul₀ hc.ne']

theorem curvature_dilate (hc : 0 < c) (Y : ConvexBody (E n)) (k : ℕ) (x : E n) :
    curvature (c • Y) k (c • x) = (c⁻¹)^k • curvature Y k x := by
  apply ContinuousLinearMap.ext
  intro v
  have hv : v ∈ Submodule.span ℝ (Set.range (exteriorPower.ιMulti ℝ k (M := E n))) :=
    by simp [exteriorPower.ιMulti_span]
  induction hv using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [map_add,map_add,ha,hb]
  | smul t a _ ha => rw [map_smul,map_smul,ha]
  | mem a ha =>
    obtain ⟨g,rfl⟩ := ha
    change exteriorPower.map k (shape (c • Y) (c • x)).toLinearMap _ =
      (c⁻¹)^k • exteriorPower.map k (shape Y x).toLinearMap _
    rw [shape_dilate hc,exteriorPower.map_apply_ιMulti,exteriorPower.map_apply_ιMulti]
    simp only [Function.comp_def,ContinuousLinearMap.coe_coe,smul_apply]
    rw [AlternatingMap.map_smul_univ _ (fun _ => c⁻¹)]
    simp

end Dar.Boundary
