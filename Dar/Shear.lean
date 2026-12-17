module

public import Dar.AffineFibers

@[expose] public section

/-!
# Removing the linear part of the fiber radius

For centered ball fibers with an affine radius, the support function
splits into a horizontal support value and a multiple of the length of
the vertical component. A positively homogeneous change of coordinates
absorbs the common linear part. Its radial projection is a homeomorphism
of the sphere fixing the horizontal directions.
-/

open Set Metric ConvexBody
open scoped Pointwise RealInnerProductSpace

namespace Dar.Schwarz
open Competitor

variable {n : ℕ} {W : Submodule ℝ (E n)}
    {X K C : ConvexBody (E n)} {f g : Wᗮ → ℝ}

theorem HasRoundFibers.congr (hf : HasRoundFibers W X f)
    (he : ∀ x, (fiber W (X : Set (E n)) x).Nonempty → f x = g x) :
    HasRoundFibers W X g := by
  intro x hx
  rw [hf x hx, he x hx]

private theorem inner_components (p x : Wᗮ) (q y : W) :
    ⟪p.val + q.val,x.val + y.val⟫ = ⟪p,x⟫ + ⟪q,y⟫ := by
  have h₁ := (Submodule.mem_orthogonal W _).mp x.property _ q.property
  have h₂ := (Submodule.mem_orthogonal W _).mp p.property _ y.property
  rw [real_inner_comm] at h₂
  rw [inner_add_right, inner_add_left, inner_add_left, h₁, h₂, add_zero, zero_add,
    Submodule.coe_inner, Submodule.coe_inner]

private theorem inner_base (ℓ p x : Wᗮ) (q y : W) :
    ⟪p.val + q.val,x.val + ‖y‖ • ℓ.val⟫ = ⟪p,x⟫ + ‖y‖ * ⟪ℓ,p⟫ := by
  have h₁ := (Submodule.mem_orthogonal W _).mp x.property _ q.property
  have h₂ := (Submodule.mem_orthogonal W _).mp ℓ.property _ q.property
  rw [inner_add_right, real_inner_smul_right, inner_add_left, inner_add_left, h₁, h₂,
    add_zero, add_zero, Submodule.coe_inner, Submodule.coe_inner]
  rw [real_inner_comm ℓ.val p.val]

private theorem ball_top (y : W) {a : ℝ} (ha : 0 ≤ a) :
    ∃ q ∈ Metric.closedBall (0 : W) a, ⟪q,y⟫ = a * ‖y‖ := by
  by_cases hy : y = 0
  · exact ⟨0, Metric.mem_closedBall_self ha, by simp [hy]⟩
  refine ⟨a • NormedSpace.normalize y, ?_, ?_⟩
  · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg ha,
      NormedSpace.norm_normalize hy, mul_one]
  · have ht : ⟪NormedSpace.normalize y,y⟫ = ‖y‖ := by
      change ⟪‖y‖⁻¹ • y,y⟫ = ‖y‖
      rw [Submodule.coe_inner, Submodule.coe_smul, real_inner_smul_left,
        real_inner_self_eq_norm_sq, Submodule.norm_coe, sq,
        inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hy)]
    rw [Submodule.coe_inner, Submodule.coe_smul, real_inner_smul_left, ← Submodule.coe_inner, ht]

/-- The maximum over each fiber is attained at a radial endpoint. -/
theorem support_shear (ℓ : Wᗮ) (a : ℝ) (hf : HasRoundFibers W X (fun x => a + ⟪ℓ,x⟫))
    (x : Wᗮ) (y : W) :
    X.innerSupportFun (x.val + y.val) =
      X.innerSupportFun (x.val + ‖y‖ • ℓ.val) + a * ‖y‖ := by
  apply le_antisymm
  · apply innerSupportFun_le_iff.mpr
    intro z hz
    let p := Wᗮ.orthogonalProjectionOnto z
    let q := W.orthogonalProjectionOnto z
    have hz' : p.val + q.val = z := decompose W z
    have hq : q ∈ fiber W (X : Set (E n)) p := (mem_fiber W _ _).mpr hz
    have hle : ‖q‖ ≤ a + ⟪ℓ,p⟫ := mem_closedBall_zero_iff.mp ((hf p ⟨q,hq⟩).subset hq)
    have hu := inner_le_innerSupportFun (x.val + ‖y‖ • ℓ.val) hz
    rw [← hz', inner_base] at hu
    rw [← hz', inner_components]
    have hh := (real_inner_le_norm q y).trans (mul_le_mul_of_nonneg_right hle (norm_nonneg y))
    linarith only [hu,hh]
  · rw [← le_sub_iff_add_le]
    apply innerSupportFun_le_iff.mpr
    intro z hz
    let p := Wᗮ.orthogonalProjectionOnto z
    let q := W.orthogonalProjectionOnto z
    have hz' : p.val + q.val = z := decompose W z
    have hx : (fiber W (X : Set (E n)) p).Nonempty := ⟨q,(mem_fiber W _ _).mpr hz⟩
    obtain ⟨v,hv,hvy⟩ := ball_top y (hf.nonneg hx)
    have hm : p.val + v.val ∈ X := (hf p hx).symm.subset hv
    have hu := inner_le_innerSupportFun (x.val + y.val) hm
    rw [inner_components, hvy] at hu
    rw [← hz', inner_base]
    linarith only [hu]

/-- A common change of horizontal direction for both support functions. -/
theorem support_sub_shear (ℓ : Wᗮ) (a b β : ℝ)
    (hf : HasRoundFibers W K (fun x => a + ⟪ℓ,x⟫))
    (hc : HasRoundFibers W C (fun x => b + ⟪ℓ,x⟫)) (x : Wᗮ) (y : W) :
    K.innerSupportFun (x.val + y.val) - β * C.innerSupportFun (x.val + y.val) =
      (K.innerSupportFun (x.val + ‖y‖ • ℓ.val) -
        β * C.innerSupportFun (x.val + ‖y‖ • ℓ.val)) + (a - β*b) * ‖y‖ := by
  rw [support_shear ℓ a hf, support_shear ℓ b hc]
  ring


/-- The change of coordinates before radial projection. -/
noncomputable def shear (ℓ : Wᗮ) (v : E n) : E n :=
  v + ‖W.orthogonalProjectionOnto v‖ • ℓ.val

theorem shear_add (ℓ x : Wᗮ) (y : W) :
    shear ℓ (x.val + y.val) = (x.val + ‖y‖ • ℓ.val) + y.val := by
  rw [shear, vertical_add, add_right_comm]

theorem continuous_shear (ℓ : Wᗮ) : Continuous (shear ℓ) :=
  continuous_id.add (W.orthogonalProjectionOnto.continuous.norm.smul continuous_const)

theorem shear_fixed (ℓ : Wᗮ) {v : E n} (hv : v ∈ Wᗮ) : shear ℓ v = v := by
  rw [shear, Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal hv, norm_zero, zero_smul,
    add_zero]

@[simp] theorem shear_vertical (ℓ : Wᗮ) (v : E n) :
    W.orthogonalProjectionOnto (shear ℓ v) = W.orthogonalProjectionOnto v := by
  rw [shear, map_add, map_smul,
    Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal ℓ.property, smul_zero, add_zero]

theorem shear_horizontal (ℓ : Wᗮ) (v : E n) :
    Wᗮ.orthogonalProjectionOnto (shear ℓ v) =
      Wᗮ.orthogonalProjectionOnto v + ‖W.orthogonalProjectionOnto v‖ • ℓ := by
  rw [shear, map_add, map_smul, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

@[simp] theorem shear_neg_shear (ℓ : Wᗮ) (v : E n) : shear (-ℓ) (shear ℓ v) = v := by
  change shear ℓ v + ‖W.orthogonalProjectionOnto (shear ℓ v)‖ • (-ℓ).val = v
  rw [shear_vertical, Submodule.coe_neg, smul_neg, shear, add_neg_cancel_right]

theorem shear_ne_zero (ℓ : Wᗮ) {v : E n} (hv : v ≠ 0) : shear ℓ v ≠ 0 := by
  intro he
  have hinv := shear_neg_shear ℓ v
  rw [he, shear_fixed (-ℓ) (Submodule.zero_mem _)] at hinv
  exact hv hinv.symm

theorem shear_smul (ℓ : Wᗮ) {t : ℝ} (ht : 0 ≤ t) (v : E n) :
    shear ℓ (t • v) = t • shear ℓ v := by
  rw [shear, map_smul, norm_smul, Real.norm_of_nonneg ht, shear, smul_add, smul_smul]

noncomputable def shearDirection (ℓ : Wᗮ) (u : U n) : U n :=
  ⟨NormedSpace.normalize (shear ℓ u.val), mem_sphere_zero_iff_norm.mpr
    (NormedSpace.norm_normalize (shear_ne_zero ℓ (ne_zero_of_mem_unit_sphere u)))⟩

theorem continuous_shearDirection (ℓ : Wᗮ) : Continuous (shearDirection ℓ) := by
  have hc := (continuous_shear ℓ).comp (continuous_subtype_val (p := fun v => v ∈ U n))
  apply Continuous.subtype_mk
  exact (hc.norm.inv₀ fun u => norm_ne_zero_iff.mpr
    (shear_ne_zero ℓ (ne_zero_of_mem_unit_sphere u))).smul hc

theorem shearDirection_inverse (ℓ : Wᗮ) (u : U n) : shearDirection (-ℓ) (shearDirection ℓ u) = u := by
  have hp := inv_pos.mpr (norm_pos_iff.mpr (shear_ne_zero ℓ (ne_zero_of_mem_unit_sphere u)))
  apply Subtype.ext
  change NormedSpace.normalize (shear (-ℓ) (‖shear ℓ u.val‖⁻¹ • shear ℓ u.val)) = u.val
  rw [shear_smul (-ℓ) hp.le, shear_neg_shear, NormedSpace.normalize_smul_of_pos hp,
    NormedSpace.normalize_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.mp u.property)]

/-- Radially normalized shear, a homeomorphism of the unit sphere. -/
noncomputable def sphereShear (ℓ : Wᗮ) : U n ≃ₜ U n where
  toFun := shearDirection ℓ
  invFun := shearDirection (-ℓ)
  left_inv := shearDirection_inverse ℓ
  right_inv := fun u => by simpa using shearDirection_inverse (-ℓ) u
  continuous_toFun := continuous_shearDirection ℓ
  continuous_invFun := continuous_shearDirection (-ℓ)

theorem sphereShear_apply (ℓ : Wᗮ) (u : U n) :
    (sphereShear ℓ u).val = NormedSpace.normalize (shear ℓ u.val) := rfl

@[simp] theorem sphereShear_symm (ℓ : Wᗮ) : (sphereShear ℓ).symm = sphereShear (-ℓ) :=
  Homeomorph.ext fun _ => rfl

theorem sphereShear_fixed (ℓ : Wᗮ) {u : U n} (hu : u.val ∈ Wᗮ) : sphereShear ℓ u = u := by
  apply Subtype.ext
  rw [sphereShear_apply, shear_fixed ℓ hu,
    NormedSpace.normalize_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.mp u.property)]


/-- The support value written in the new coordinates, without normalizing. -/
theorem support_sheared (ℓ : Wᗮ) (a : ℝ) (hf : HasRoundFibers W X (fun x => a + ⟪ℓ,x⟫))
    (v : E n) :
    X.innerSupportFun v =
      X.innerSupportFun (Wᗮ.orthogonalProjectionOnto (shear ℓ v)).val +
        a * ‖W.orthogonalProjectionOnto (shear ℓ v)‖ := by
  rw [shear_horizontal, shear_vertical, Submodule.coe_add, Submodule.coe_smul,
    ← support_shear ℓ a hf, decompose]

/-- On the sphere radial projection introduces the same positive factor
in the two support values. -/
theorem positive_sphereShear (ℓ : Wᗮ) (a b β : ℝ)
    (hf : HasRoundFibers W K (fun x => a + ⟪ℓ,x⟫))
    (hc : HasRoundFibers W C (fun x => b + ⟪ℓ,x⟫)) (u : U n) :
    β * h C u < h K u ↔
      0 < (K.innerSupportFun (Wᗮ.orthogonalProjectionOnto (sphereShear ℓ u).val).val -
        β * C.innerSupportFun (Wᗮ.orthogonalProjectionOnto (sphereShear ℓ u).val).val) +
        (a - β*b) * ‖W.orthogonalProjectionOnto (sphereShear ℓ u).val‖ := by
  let t := ‖shear ℓ u.val‖⁻¹
  have ht : 0 < t := inv_pos.mpr (norm_pos_iff.mpr (shear_ne_zero ℓ (ne_zero_of_mem_unit_sphere u)))
  have he : (sphereShear ℓ u).val = t • shear ℓ u.val := rfl
  rw [he, map_smul, Submodule.coe_smul, map_smul, norm_smul, Real.norm_of_nonneg ht.le,
    innerSupportFun_smul_of_nonneg _ _ ht.le, innerSupportFun_smul_of_nonneg _ _ ht.le]
  unfold h
  rw [support_sheared ℓ b hc u.val, support_sheared ℓ a hf u.val, ← sub_pos, ← mul_pos_iff_of_pos_left ht]
  ring_nf

end Dar.Schwarz
