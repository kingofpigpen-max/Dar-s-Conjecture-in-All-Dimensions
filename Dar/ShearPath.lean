module

public import Dar.Shear

@[expose] public section

/-!
# Paths in sheared coordinates

Scale the two components separately before undoing the shear. The
support difference on this path is linear in the two scale factors.
-/

open Set Metric ConvexBody
open scoped Pointwise RealInnerProductSpace

namespace Dar.Schwarz
open Competitor

variable {n : ℕ} {W : Submodule ℝ (E n)} {K C : ConvexBody (E n)} {a b β : ℝ}

def level (K C : ConvexBody (E n)) (β : ℝ) : Set (U n) :=
  {u | β * h C u < h K u}

def horizontal (W : Submodule ℝ (E n)) : Set (U n) := {u | u.val ∈ Wᗮ}

/-- The vertical sphere in the new coordinates, pulled back to the
original sphere. It is independent of the choice of level. -/
noncomputable def verticalTarget (ℓ : Wᗮ) : Set (U n) := sphereShear ℓ ⁻¹' {u | u.val ∈ W}

noncomputable def subspaceSphere (W : Submodule ℝ (E n)) :
    ↥{u : U n | u.val ∈ W} ≃ₜ sphere (0 : W) 1 where
  toFun u := ⟨⟨u.val.val,u.property⟩,
    mem_sphere_zero_iff_norm.mpr (mem_sphere_zero_iff_norm.mp u.val.property)⟩
  invFun u := ⟨⟨u.val.val,
    mem_sphere_zero_iff_norm.mpr (mem_sphere_zero_iff_norm.mp u.property)⟩,u.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  continuous_invFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _

noncomputable def verticalHomeomorph (ℓ : Wᗮ) :
    ↥(verticalTarget ℓ) ≃ₜ sphere (0 : W) 1 :=
  ((sphereShear ℓ).subtype (fun _ => Iff.rfl)).trans (subspaceSphere W)

namespace ShearPath

noncomputable def base (ℓ : Wᗮ) (v : E n) := Wᗮ.orthogonalProjectionOnto (shear ℓ v)
noncomputable def vert (W : Submodule ℝ (E n)) (v : E n) := W.orthogonalProjectionOnto v

theorem continuous_base (ℓ : Wᗮ) : Continuous (base ℓ) :=
  Wᗮ.orthogonalProjectionOnto.continuous.comp (continuous_shear ℓ)

theorem continuous_vert (W : Submodule ℝ (E n)) : Continuous (vert W) :=
  W.orthogonalProjectionOnto.continuous

theorem mem_vertical (ℓ : Wᗮ) {u : U n} : u ∈ verticalTarget ℓ ↔ base ℓ u.val = 0 := by
  have hn := norm_ne_zero_iff.mpr (shear_ne_zero ℓ (ne_zero_of_mem_unit_sphere u))
  change ‖shear ℓ u.val‖⁻¹ • shear ℓ u.val ∈ W ↔
    Wᗮ.orthogonalProjectionOnto (shear ℓ u.val) = 0
  rw [W.smul_mem_iff (inv_ne_zero hn), Submodule.orthogonalProjectionOnto_eq_zero_iff,
    Submodule.orthogonal_orthogonal]

theorem mem_horizontal (W : Submodule ℝ (E n)) {u : U n} :
    u ∈ horizontal W ↔ vert W u.val = 0 :=
  Submodule.orthogonalProjectionOnto_eq_zero_iff.symm

/-- Scale the base by s and the vertical component by t. -/
noncomputable def path (ℓ : Wᗮ) (s t : ℝ) (v : E n) :=
  shear (-ℓ) ((s • base ℓ v).val + (t • vert W v).val)

theorem continuous_path (ℓ : Wᗮ) {Y : Type} [TopologicalSpace Y]
    {s t : Y → ℝ} {v : Y → E n} (hs : Continuous s) (ht : Continuous t) (hv : Continuous v) :
    Continuous (fun z => path ℓ (s z) (t z) (v z)) :=
  (continuous_shear (-ℓ)).comp
    ((continuous_subtype_val.comp (hs.smul ((continuous_base ℓ).comp hv))).add
      (continuous_subtype_val.comp (ht.smul ((continuous_vert W).comp hv))))

theorem undo (ℓ : Wᗮ) (s t : ℝ) (v : E n) :
    shear ℓ (path ℓ s t v) = (s • base ℓ v).val + (t • vert W v).val := by
  unfold path
  simpa only [neg_neg] using shear_neg_shear (-ℓ) ((s • base ℓ v).val + (t • vert W v).val)

theorem base_path (ℓ : Wᗮ) (s t : ℝ) (v : E n) :
    base ℓ (path ℓ s t v) = s • base ℓ v := by
  change Wᗮ.orthogonalProjectionOnto (shear ℓ (path ℓ s t v)) = _
  rw [undo,base_add]

theorem vert_path (ℓ : Wᗮ) (s t : ℝ) (v : E n) :
    vert W (path ℓ s t v) = t • vert W v := by
  change W.orthogonalProjectionOnto (path ℓ s t v) = _
  rw [← shear_vertical ℓ,undo,vertical_add]

@[simp] theorem path_one (ℓ : Wᗮ) (v : E n) : path ℓ 1 1 v = v := by
  have he := decompose W (shear ℓ v)
  rw [shear_vertical] at he
  unfold path base vert
  rw [one_smul,one_smul,he,shear_neg_shear]

theorem path_ne (ℓ : Wᗮ) {v : E n} (hv : v ≠ 0) :
    base ℓ v ≠ 0 ∨ vert W v ≠ 0 := by
  by_contra! h
  have he := path_one ℓ v
  unfold path at he
  rw [h.1,h.2,smul_zero,smul_zero,Submodule.coe_zero,Submodule.coe_zero,zero_add,
    shear_fixed (-ℓ) (Submodule.zero_mem _)] at he
  exact hv he.symm

noncomputable def difference (K C : ConvexBody (E n)) (β : ℝ) (v : E n) :=
  K.innerSupportFun v - β * C.innerSupportFun v

theorem difference_path (ℓ : Wᗮ)
    (hf : HasRoundFibers W K (fun x => a + ⟪ℓ,x⟫))
    (hc : HasRoundFibers W C (fun x => b + ⟪ℓ,x⟫))
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (v : E n) :
    difference K C β (path ℓ s t v) =
      s * difference K C β (base ℓ v).val + t * ((a - β*b) * ‖vert W v‖) := by
  have he (X : ConvexBody (E n)) (c : ℝ) (hx : HasRoundFibers W X (fun x => c + ⟪ℓ,x⟫)) :
      X.innerSupportFun (path ℓ s t v) =
      s * X.innerSupportFun (base ℓ v).val + c * (t * ‖vert W v‖) := by
    rw [support_sheared ℓ c hx,undo,base_add,vertical_add,Submodule.coe_smul,
      innerSupportFun_smul_of_nonneg _ _ hs,norm_smul,Real.norm_of_nonneg ht]
  unfold difference
  rw [he K a hf,he C b hc]
  ring

theorem difference_eq (ℓ : Wᗮ)
    (hf : HasRoundFibers W K (fun x => a + ⟪ℓ,x⟫))
    (hc : HasRoundFibers W C (fun x => b + ⟪ℓ,x⟫)) (v : E n) :
    difference K C β v =
      difference K C β (base ℓ v).val + (a - β*b) * ‖vert W v‖ := by
  simpa only [path_one,one_mul] using
    difference_path (β := β) ℓ hf hc zero_le_one zero_le_one v

end ShearPath
end Dar.Schwarz
