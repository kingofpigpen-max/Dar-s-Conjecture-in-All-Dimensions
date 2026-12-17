module

public import Dar.ShearPath
public import Dar.NearRetract

@[expose] public section

/-!
# Horizontal deformation on a neighborhood of a closed support level

Remove the directions whose sheared horizontal projection vanishes.
This leaves an open set containing the entire horizontal sphere as well
as the closed complement of the level. Shrinking the vertical component
there fixes the horizontal sphere and preserves the complement.
-/

open Set Metric ConvexBody
open scoped Pointwise RealInnerProductSpace

namespace Dar.Schwarz
open Competitor Vanishing ShearPath

variable {n : ℕ} {W : Submodule ℝ (E n)} {K C : ConvexBody (E n)} {a b β : ℝ}

/-- The natural inclusion of the horizontal sphere. -/
noncomputable def horizontalInclusion (W : Submodule ℝ (E n)) :
    C(↥(sphere (0 : Wᗮ) 1),U n) :=
  ⟨fun y => ((subspaceSphere Wᗮ).symm y).val,
    continuous_subtype_val.comp (subspaceSphere Wᗮ).symm.continuous⟩

theorem isEmbedding_horizontalInclusion (W : Submodule ℝ (E n)) :
    Topology.IsEmbedding (horizontalInclusion W) :=
  Topology.IsEmbedding.subtypeVal.comp (subspaceSphere Wᗮ).symm.isEmbedding

theorem range_horizontalInclusion (W : Submodule ℝ (E n)) :
    Set.range (horizontalInclusion W) = horizontal W := by
  ext u
  constructor
  · rintro ⟨y,rfl⟩
    exact y.val.property
  · intro hu
    exact ⟨subspaceSphere Wᗮ ⟨u,hu⟩,rfl⟩

private theorem normalized_compl {v : E n} (hv : v ≠ 0)
    (hle : difference K C β v ≤ 0) :
    (⟨NormedSpace.normalize v,
      mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize hv)⟩ : U n) ∈
      (level K C β)ᶜ := by
  have hp := inv_pos.mpr (norm_pos_iff.mpr hv)
  change ¬ β * C.innerSupportFun (‖v‖⁻¹ • v) < K.innerSupportFun (‖v‖⁻¹ • v)
  rw [not_lt,innerSupportFun_smul_of_nonneg _ _ hp.le,innerSupportFun_smul_of_nonneg _ _ hp.le,
    mul_left_comm,mul_le_mul_iff_right₀ hp]
  exact sub_nonpos.mp hle

/-- The retraction may be defined on a neighborhood of the complement
and the full horizontal sphere, uniformly in the level. -/
theorem near_compl (ℓ : Wᗮ)
    (hf : HasRoundFibers W K (fun x => a + ⟪ℓ,x⟫))
    (hc : HasRoundFibers W C (fun x => b + ⟪ℓ,x⟫)) (hη : 0 < a - β*b) :
    NearRetract (horizontalInclusion W) (level K C β)ᶜ := by
  let G := {u : U n | base ℓ u.val ≠ 0}
  let j := horizontalInclusion W
  have hop : IsOpen G :=
    isOpen_ne_fun ((continuous_base ℓ).comp continuous_subtype_val) continuous_const
  have hle (u : U n) (hu : u ∈ (level K C β)ᶜ) :
      difference K C β (base ℓ u.val).val + (a - β*b) * ‖vert W u.val‖ ≤ 0 := by
    rw [← difference_eq ℓ hf hc]
    exact sub_nonpos.mpr (le_of_not_gt hu)
  have hsub : (level K C β)ᶜ ⊆ G := by
    intro u hu he
    have hv := (path_ne ℓ (ne_zero_of_mem_unit_sphere u)).resolve_left (not_not.mpr he)
    have hz := hle u hu
    rw [he,Submodule.coe_zero,show difference K C β 0 = 0 by simp [difference],zero_add] at hz
    exact (mul_pos hη (norm_pos_iff.mpr hv)).not_ge hz
  have hjv (y) : vert W (j y).val = 0 :=
    (mem_horizontal W).mp (show (j y).val ∈ Wᗮ from y.val.property)
  have hj (y) : j y ∈ G :=
    (path_ne ℓ (ne_zero_of_mem_unit_sphere (j y))).resolve_right (not_not.mpr (hjv y))
  let F (z : unitInterval × G) := path ℓ 1 z.1.val z.2.val.val
  have hF : Continuous F :=
    continuous_path ℓ continuous_const (continuous_subtype_val.comp continuous_fst)
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
  have hn (z : unitInterval × G) : F z ≠ 0 := by
    intro he
    have h := base_path ℓ 1 z.1.val z.2.val.val
    rw [show path ℓ 1 z.1.val z.2.val.val = 0 from he,one_smul,base,
      shear_fixed ℓ (Submodule.zero_mem _),map_zero] at h
    exact z.2.property h.symm
  let H (z : unitInterval × G) : U n :=
    ⟨NormedSpace.normalize (F z),mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize (hn z))⟩
  have hH : Continuous H := by
    apply Continuous.subtype_mk
    exact (hF.norm.inv₀ fun z => norm_ne_zero_iff.mpr (hn z)).smul hF
  have hself (t : unitInterval) (x : G) (hx : F (t,x) = x.val.val) : H (t,x) = x.val := by
    apply Subtype.ext
    change NormedSpace.normalize (F (t,x)) = x.val.val
    rw [hx,NormedSpace.normalize_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.mp x.val.property)]
  have hfix (t : unitInterval) (y) : H (t,⟨j y,hj y⟩) = j y := by
    apply hself
    change path ℓ 1 t.val (j y).val = (j y).val
    simpa only [path,hjv y,smul_zero] using path_one ℓ (j y).val
  have h0 (x : G) : H (0,x) ∈ horizontal W := by
    rw [mem_horizontal]
    change W.orthogonalProjectionOnto (‖F (0,x)‖⁻¹ • F (0,x)) = 0
    rw [map_smul]
    have hzero : vert W (F (0,x)) = 0 := by
      change vert W (path ℓ 1 (0:ℝ) x.val.val) = 0
      rw [vert_path]
      exact zero_smul _ _
    exact (congrArg (fun z : W => ‖F (0,x)‖⁻¹ • z) hzero).trans (smul_zero _)
  let p : C(↥G,↥(horizontal W)) := ⟨fun x => ⟨H (0,x),h0 x⟩,
    (hH.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  let r : C(↥G,↥(sphere (0 : Wᗮ) 1)) := ⟨fun x => subspaceSphere Wᗮ (p x),
    (subspaceSphere Wᗮ).continuous.comp p.continuous⟩
  refine ⟨G,hop,hsub,hj,r,?_,?_,?_,?_⟩
  · intro y
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun u : U n => u.val) (hfix 0 y)
  · exact { toFun := H
            continuous_toFun := hH
            map_zero_left := fun _ => rfl
            map_one_left := fun x => hself 1 x (path_one ℓ _) }
  · intro t x hx
    apply normalized_compl (hn (t,x))
    change difference K C β (path ℓ 1 t.val x.val.val) ≤ 0
    rw [difference_path ℓ hf hc zero_le_one t.property.1,one_mul]
    exact le_trans (add_le_add_right (mul_le_of_le_one_left
      (mul_nonneg hη.le (norm_nonneg _)) t.property.2) _) (hle x.val hx)
  · exact hfix

end Dar.Schwarz
