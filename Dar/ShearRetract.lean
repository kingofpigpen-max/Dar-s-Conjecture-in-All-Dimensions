module

public import Dar.ShearPath
public import Dar.Singular

@[expose] public section

/-!
# Deformation retractions of sheared support levels

The sign of the vertical coefficient determines whether the horizontal
deformation preserves the open level or its closed complement. When the
base projections coincide, a vertical deformation of the open level
preserves the same sphere at every level with positive coefficient.
-/

open Set Metric ConvexBody
open scoped Pointwise RealInnerProductSpace

namespace Dar.Schwarz
open Competitor Vanishing

/-- A strong deformation retraction onto a specified subset. -/
def Deforms {Y : Type} [TopologicalSpace Y] {A B : Set Y} (i : A ⊆ B) : Prop :=
  ∃ p : C(↥B,↥A), p.comp (ContinuousMap.inclusion i) = ContinuousMap.id A ∧
    ((ContinuousMap.inclusion i).comp p).HomotopicRel (ContinuousMap.id B)
      {x : B | x.val ∈ A}

theorem Deforms.leftInverse {Y : Type} [TopologicalSpace Y] {A B : Set Y} {i : A ⊆ B}
    (hd : Deforms i) (k : ℕ) :
    ∃ p : (singular Y).group k B →ₗ[ℝ] (singular Y).group k A,
      Function.LeftInverse p ((singular Y).induced k i) := by
  obtain ⟨p,hp,_⟩ := hd
  exact ⟨singularMap k p, singular_induced_leftInverse k i p
    (by rw [hp])⟩

theorem Deforms.surjective {Y : Type} [TopologicalSpace Y] {A B : Set Y} {i : A ⊆ B}
    (hd : Deforms i) (k : ℕ) : Function.Surjective ((singular Y).induced k i) := by
  obtain ⟨p,_,hp⟩ := hd
  exact singular_induced_surjective k i p hp.homotopic

variable {n : ℕ} {W : Submodule ℝ (E n)} {K C : ConvexBody (E n)} {a b β : ℝ}

namespace ShearPath

private noncomputable def radial (v : E n) (hv : v ≠ 0) : U n :=
  ⟨NormedSpace.normalize v, mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize hv)⟩

private theorem radial_level {v : E n} (hv : v ≠ 0) :
    radial v hv ∈ level K C β ↔ 0 < difference K C β v := by
  have hp := inv_pos.mpr (norm_pos_iff.mpr hv)
  change β * C.innerSupportFun (‖v‖⁻¹ • v) < K.innerSupportFun (‖v‖⁻¹ • v) ↔ _
  rw [innerSupportFun_smul_of_nonneg _ _ hp.le, innerSupportFun_smul_of_nonneg _ _ hp.le,
    mul_left_comm, mul_lt_mul_iff_right₀ hp, difference, sub_pos]

private theorem radial_base (ℓ : Wᗮ) {v : E n} (hv : v ≠ 0) (hz : base ℓ v = 0) :
    radial v hv ∈ verticalTarget ℓ := by
  rw [mem_vertical]
  change Wᗮ.orthogonalProjectionOnto (shear ℓ (‖v‖⁻¹ • v)) = 0
  rw [shear_smul ℓ (by positivity),map_smul]
  exact (congrArg (fun z : Wᗮ => ‖v‖⁻¹ • z) hz).trans (smul_zero _)

private theorem radial_vert {v : E n} (hv : v ≠ 0) (hz : vert W v = 0) :
    radial v hv ∈ horizontal W := by
  rw [mem_horizontal]
  change W.orthogonalProjectionOnto (‖v‖⁻¹ • v) = 0
  rw [map_smul]
  exact (congrArg (fun z : W => ‖v‖⁻¹ • z) hz).trans (smul_zero _)

/-- Radially project a path of vectors. In this convention time 0 is the
retraction and time 1 is the identity. -/
private theorem deforms_of_path {A B : Set (U n)} (i : A ⊆ B)
    (F : unitInterval → U n → E n) (hc : Continuous (Function.uncurry F))
    (hn : ∀ t u, u ∈ B → F t u ≠ 0)
    (hm : ∀ t u (hu : u ∈ B), radial (F t u) (hn t u hu) ∈ B)
    (h₀ : ∀ u (hu : u ∈ B), radial (F 0 u) (hn 0 u hu) ∈ A)
    (h₁ : ∀ u, F 1 u = u.val) (hfix : ∀ t u, u ∈ A → F t u = u.val) :
    Deforms i := by
  let G (z : unitInterval × B) := F z.1 z.2.val
  have hg : Continuous G :=
    hc.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  let H (z : unitInterval × B) : U n := radial (G z) (hn z.1 z.2.val z.2.property)
  have hcH : Continuous H := by
    apply Continuous.subtype_mk
    exact (hg.norm.inv₀ fun z => norm_ne_zero_iff.mpr (hn z.1 _ z.2.property)).smul hg
  have he (t : unitInterval) (x : B) (hx : F t x.val = x.val.val) : H (t,x) = x.val := by
    apply Subtype.ext
    change NormedSpace.normalize (F t x.val) = x.val.val
    rw [hx, NormedSpace.normalize_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.mp x.val.property)]
  let p : C(↥B,↥A) := ⟨fun x => ⟨H (0,x), h₀ x.val x.property⟩,
    (hcH.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  refine ⟨p, ?_, ?_⟩
  · apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    exact he 0 ⟨x.val,i x.property⟩ (hfix 0 x.val x.property)
  · refine ⟨{ toFun := fun z => ⟨H z, hm z.1 z.2.val z.2.property⟩
              continuous_toFun := hcH.subtype_mk _
              map_zero_left := fun _ => rfl
              map_one_left := fun x => Subtype.ext (he 1 x (h₁ _))
              prop' := ?_ }⟩
    intro t x hx
    exact Subtype.ext ((he t x (hfix t x.val hx)).trans (he 0 x (hfix 0 x.val hx)).symm)


private theorem horizontal_deformation (ℓ : Wᗮ) {B : Set (U n)}
    (hq : ∀ u ∈ B, base ℓ u.val ≠ 0)
    (hpath : ∀ (t : unitInterval) (u : U n), u ∈ B →
      ∀ hn : path ℓ 1 t.val u.val ≠ 0, radial _ hn ∈ B) :
    Deforms (inter_subset_left : B ∩ horizontal W ⊆ B) := by
  have hn (t : unitInterval) (u : U n) (hu : u ∈ B) : path ℓ 1 t.val u.val ≠ 0 := by
    intro he
    have h := base_path ℓ 1 t.val u.val
    rw [he,one_smul,base, shear_fixed ℓ (Submodule.zero_mem _), map_zero] at h
    exact hq u hu h.symm
  refine deforms_of_path inter_subset_left (fun t u => path ℓ 1 t.val u.val)
    (continuous_path ℓ continuous_const (continuous_subtype_val.comp continuous_fst)
      (continuous_subtype_val.comp continuous_snd)) hn
    (fun t u hu => hpath t u hu _) ?_ (fun u => path_one ℓ u.val) ?_
  · intro u hu
    exact ⟨hpath 0 u hu _, radial_vert _ (by rw [vert_path]; exact zero_smul _ _)⟩
  · intro t u hu
    have hv := (mem_horizontal W).mp hu.2
    have he := path_one ℓ u.val
    simpa only [path,hv,smul_zero] using he

private theorem diff_zero : difference K C β 0 = 0 := by
  simp [difference]

end ShearPath

open ShearPath

/-- A nonpositive vertical coefficient keeps every positive point in
the open level while the vertical component is contracted. -/
theorem retract_level (ℓ : Wᗮ)
    (hf : HasRoundFibers W K (fun x => a + ⟪ℓ,x⟫))
    (hc : HasRoundFibers W C (fun x => b + ⟪ℓ,x⟫)) (hη : a - β*b ≤ 0) :
    Deforms (inter_subset_left : level K C β ∩ horizontal W ⊆ level K C β) := by
  have hle (u : U n) (hu : u ∈ level K C β) (t : ℝ) (ht : t ≤ 1) :
      0 < difference K C β (base ℓ u.val).val + t * ((a - β*b) * ‖vert W u.val‖) := by
    have hp : 0 < difference K C β u.val := sub_pos.mpr hu
    rw [difference_eq ℓ hf hc] at hp
    have hn := mul_nonpos_of_nonpos_of_nonneg hη (norm_nonneg (vert W u.val))
    exact hp.trans_le (add_le_add_right (by simpa using mul_le_mul_of_nonpos_right ht hn) _)
  apply horizontal_deformation ℓ
  · intro u hu he
    have hz := hle u hu 0 zero_le_one
    rw [he,Submodule.coe_zero,diff_zero,zero_mul,zero_add] at hz
    exact (lt_irrefl _ hz)
  · intro t u hu hn
    rw [radial_level, difference_path ℓ hf hc zero_le_one t.property.1,one_mul]
    exact hle u hu _ t.property.2

/-- For a positive coefficient the same deformation preserves the
closed complement of the open level. -/
theorem retract_compl (ℓ : Wᗮ)
    (hf : HasRoundFibers W K (fun x => a + ⟪ℓ,x⟫))
    (hc : HasRoundFibers W C (fun x => b + ⟪ℓ,x⟫)) (hη : 0 < a - β*b) :
    Deforms (inter_subset_left : (level K C β)ᶜ ∩ horizontal W ⊆ (level K C β)ᶜ) := by
  have hle (u : U n) (hu : u ∈ (level K C β)ᶜ) :
      difference K C β (base ℓ u.val).val + (a - β*b) * ‖vert W u.val‖ ≤ 0 := by
    rw [← difference_eq ℓ hf hc]
    exact sub_nonpos.mpr (le_of_not_gt hu)
  apply horizontal_deformation ℓ
  · intro u hu he
    have hv := (path_ne ℓ (ne_zero_of_mem_unit_sphere u)).resolve_left (not_not.mpr he)
    have hz := hle u hu
    rw [he,Submodule.coe_zero,diff_zero,zero_add] at hz
    exact (mul_pos hη (norm_pos_iff.mpr hv)).not_ge hz
  · intro t u hu hn
    rw [mem_compl_iff,radial_level,not_lt,difference_path ℓ hf hc zero_le_one t.property.1,one_mul]
    exact le_trans (add_le_add_right (mul_le_of_le_one_left
      (mul_nonneg hη.le (norm_nonneg _)) t.property.2) _) (hle u hu)


/-- The target sphere is common to all levels having positive
vertical coefficient. -/
theorem vertical_subset (ℓ : Wᗮ)
    (hf : HasRoundFibers W K (fun x => a + ⟪ℓ,x⟫))
    (hc : HasRoundFibers W C (fun x => b + ⟪ℓ,x⟫)) (hη : 0 < a - β*b) :
    verticalTarget ℓ ⊆ level K C β := by
  intro u hu
  have hq := (mem_vertical ℓ).mp hu
  have hv := (path_ne ℓ (ne_zero_of_mem_unit_sphere u)).resolve_left (not_not.mpr hq)
  suffices 0 < difference K C β u.val from sub_pos.mp this
  rw [difference_eq ℓ hf hc, hq, Submodule.coe_zero, diff_zero, zero_add]
  exact mul_pos hη (norm_pos_iff.mpr hv)

private theorem inner_base_projection (x : Wᗮ) (z : E n) :
    ⟪z,x.val⟫ = ⟪(Wᗮ.orthogonalProjectionOnto z).val,x.val⟫ := by
  have he := (Submodule.mem_orthogonal W _).mp x.property _
    (W.orthogonalProjectionOnto z).property
  exact (congrArg (fun y : E n => ⟪y,x.val⟫) (decompose W z).symm).trans
    ((inner_add_left _ _ _).trans (by rw [he,add_zero]))

/-- A nonpositive support difference on the horizontal subspace
allows the entire open level to contract onto the vertical target. -/
theorem retract_vertical_of_nonpos (ℓ : Wᗮ)
    (hf : HasRoundFibers W K (fun x => a + ⟪ℓ,x⟫))
    (hc : HasRoundFibers W C (fun x => b + ⟪ℓ,x⟫)) (hη : 0 < a - β*b)
    (hle : ∀ x : Wᗮ, difference K C β x.val ≤ 0) :
    Deforms (vertical_subset ℓ hf hc hη) := by
  have hp (u : U n) (hu : u ∈ level K C β) :
      0 < difference K C β (base ℓ u.val).val + (a - β*b) * ‖vert W u.val‖ := by
    rw [← difference_eq ℓ hf hc]
    exact sub_pos.mpr hu
  have hv (u : U n) (hu : u ∈ level K C β) : vert W u.val ≠ 0 := by
    intro he
    have hz := hp u hu
    rw [he,norm_zero,mul_zero,add_zero] at hz
    exact hz.not_ge (hle _)
  have hn (t : unitInterval) (u : U n) (hu : u ∈ level K C β) :
      path ℓ t.val 1 u.val ≠ 0 := by
    intro he
    have hi := vert_path ℓ t.val 1 u.val
    rw [he,one_smul,vert,map_zero] at hi
    exact hv u hu hi.symm
  refine deforms_of_path (vertical_subset ℓ hf hc hη) (fun t u => path ℓ t.val 1 u.val)
    (continuous_path ℓ (continuous_subtype_val.comp continuous_fst) continuous_const
      (continuous_subtype_val.comp continuous_snd)) hn ?_ ?_ (fun u => path_one ℓ u.val) ?_
  · intro t u hu
    rw [radial_level, difference_path ℓ hf hc t.property.1 zero_le_one,one_mul]
    exact (hp u hu).trans_le (add_le_add_left (by
      simpa using mul_le_mul_of_nonpos_right t.property.2 (hle (base ℓ u.val))) _)
  · intro u hu
    exact radial_base ℓ _ (by rw [base_path]; exact zero_smul _ _)
  · intro t u hu
    have hq := (mem_vertical ℓ).mp hu
    have he := path_one ℓ u.val
    simpa only [path,hq,smul_zero] using he

/-- Inclusion of the base projections is sufficient for the vertical
deformation. -/
theorem retract_vertical_of_subset (ℓ : Wᗮ)
    (hf : HasRoundFibers W K (fun x => a + ⟪ℓ,x⟫))
    (hc : HasRoundFibers W C (fun x => b + ⟪ℓ,x⟫)) (hη : 0 < a - β*b)
    (hβ : 1 ≤ β) (h0 : (0 : E n) ∈ C)
    (heq : Wᗮ.orthogonalProjectionOnto '' (K : Set (E n)) ⊆
      Wᗮ.orthogonalProjectionOnto '' (C : Set (E n))) :
    Deforms (vertical_subset ℓ hf hc hη) := by
  have hle (x : Wᗮ) : difference K C β x.val ≤ 0 := by
    have hpos : 0 ≤ C.innerSupportFun x.val := by
      simpa using inner_le_innerSupportFun x.val h0
    refine sub_nonpos.mpr (le_trans ?_ (le_mul_of_one_le_left hpos hβ))
    apply innerSupportFun_le_iff.mpr
    intro z hz
    obtain ⟨y,hy,hyz⟩ := heq (mem_image_of_mem _ hz)
    rw [inner_base_projection x z,← hyz,← inner_base_projection]
    exact inner_le_innerSupportFun _ hy
  exact retract_vertical_of_nonpos ℓ hf hc hη hle

theorem retract_vertical (ℓ : Wᗮ)
    (hf : HasRoundFibers W K (fun x => a + ⟪ℓ,x⟫))
    (hc : HasRoundFibers W C (fun x => b + ⟪ℓ,x⟫)) (hη : 0 < a - β*b)
    (hβ : 1 ≤ β) (h0 : (0 : E n) ∈ C)
    (heq : Wᗮ.orthogonalProjectionOnto '' (K : Set (E n)) =
      Wᗮ.orthogonalProjectionOnto '' (C : Set (E n))) :
    Deforms (vertical_subset ℓ hf hc hη) :=
  retract_vertical_of_subset ℓ hf hc hη hβ h0 heq.subset

end Dar.Schwarz
