module

public import Dar.FormFlatten

@[expose] public section

/-!
# Smooth charts adapted to a transverse field

A regular defining function and a transverse field determine a smooth
coordinate system carrying the positive side to a fixed half-space.
The normal-coordinate identity holds on the entire boundary patch.
-/

open Module Set Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace Dar.Forms.Halfspace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e x : E} {f : E → ℝ} {N : E → E}

structure FlatChart (e : E) (f : E → ℝ) (N : E → E) extends OpenPartialHomeomorph E E where
  height : ∀ z ∈ toOpenPartialHomeomorph.source, ⟪e,toOpenPartialHomeomorph z⟫ = f z
  smooth : ∀ z ∈ toOpenPartialHomeomorph.source, ContDiffAt ℝ ∞ toOpenPartialHomeomorph z
  regular : ∀ z ∈ toOpenPartialHomeomorph.source,
    (fderiv ℝ toOpenPartialHomeomorph z).IsInvertible
  normal : ∀ z ∈ toOpenPartialHomeomorph.source, f z = 0 →
    fderiv ℝ toOpenPartialHomeomorph z (N z) = fderiv ℝ f z (N z) • e

namespace FlatChart

variable (D : FlatChart e f N)

theorem positive {z : E} (hz : z ∈ D.source) :
    0 < ⟪e,D.toOpenPartialHomeomorph z⟫ ↔ 0 < f z := by rw [D.height z hz]

theorem inverse_height {z : E} (hz : z ∈ D.target) :
    f (D.symm z) = ⟪e,z⟫ := by
  rw [← D.height _ (D.map_target hz),D.right_inv hz]

variable [FiniteDimensional ℝ E]

theorem inverse_smooth {z : E} (hz : z ∈ D.target) : ContDiffAt ℝ ∞ D.symm z := by
  have hu := D.map_target hz
  have hs := D.smooth _ hu
  obtain ⟨L,hL⟩ := D.regular _ hu
  exact D.toOpenPartialHomeomorph.contDiffAt_symm hz
    (show HasFDerivAt D.toOpenPartialHomeomorph (L : E →L[ℝ] E) (D.symm z) by
      rw [hL]
      exact (hs.differentiableAt (by simp)).hasFDerivAt) hs

theorem inverse_normal {z : E} (hz : z ∈ D.target) (he : ⟪e,z⟫ = 0) :
    fderiv ℝ f (D.symm z) (N (D.symm z)) • fderiv ℝ D.symm z e = N (D.symm z) := by
  let g := D.toOpenPartialHomeomorph
  have hu := D.map_target hz
  have hs : DifferentiableAt ℝ g (D.symm z) := (D.smooth _ hu).differentiableAt (by simp)
  have hi : DifferentiableAt ℝ D.symm (g (D.symm z)) := by
    rw [show g (D.symm z) = z from D.right_inv hz]
    exact (D.inverse_smooth hz).differentiableAt (by simp)
  have heq : D.symm ∘ g =ᶠ[𝓝 (D.symm z)] id := by
    filter_upwards [g.open_source.mem_nhds hu] with u h using g.left_inv h
  have h := heq.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ hi hs,fderiv_id,show g (D.symm z) = z from D.right_inv hz] at h
  have hv := DFunLike.congr_fun h (N (D.symm z))
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,
    D.normal _ hu ((D.inverse_height hz).trans he),map_smul] at hv
  exact hv

end FlatChart

variable [FiniteDimensional ℝ E]

theorem flat_chart (he : ‖e‖ = 1) (hx : f x = 0)
    (hf : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ f z)
    (hN : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ N z)
    (ht : fderiv ℝ f x (N x) ≠ 0) {U : Set E} (hu : U ∈ 𝓝 x) :
    ∃ D : FlatChart e f N, x ∈ D.source ∧ D.source ⊆ U := by
  have hn : N x ≠ 0 := by intro h; exact ht (by rw [h,map_zero])
  obtain ⟨P,hP,hk⟩ := transverse_projection he hn
  let g := flatten e P f N
  have hs : ContDiffAt ℝ ∞ g x := flatten_smooth e P hf.self_of_nhds hN.self_of_nhds ht
  have hi : (fderiv ℝ g x).IsInvertible :=
    ⟨(LinearEquiv.ofInjectiveEndo (fderiv ℝ g x).toLinearMap
      (flatten_injective he hP hf.self_of_nhds hN.self_of_nhds ht hx hk)).toContinuousLinearEquiv,
      rfl⟩
  have hr : ∀ᶠ z in 𝓝 x, (fderiv ℝ g z).IsInvertible :=
    (hs.continuousAt_fderiv (by simp)).eventually hi.eventually_nhds
  have hd : ∀ᶠ z in 𝓝 x, fderiv ℝ f z (N z) ≠ 0 :=
    ((hf.self_of_nhds.continuousAt_fderiv (by simp)).clm_apply
      hN.self_of_nhds.continuousAt).eventually_ne ht
  obtain ⟨V,hV,ho,hxV⟩ := mem_nhds_iff.mp
    ((((hr.and hf).and hN).and hd).and (show ∀ᶠ z in 𝓝 x, z ∈ U from hu) :
      {z | ((((fderiv ℝ g z).IsInvertible ∧ ContDiffAt ℝ ∞ f z) ∧
        ContDiffAt ℝ ∞ N z) ∧ fderiv ℝ f z (N z) ≠ 0) ∧ z ∈ U} ∈ 𝓝 x)
  obtain ⟨L,hL⟩ := hi
  have hL' : HasFDerivAt g (L : E →L[ℝ] E) x := by
    rw [hL]
    exact (hs.differentiableAt (by simp)).hasFDerivAt
  let J := hs.toOpenPartialHomeomorph g hL' (by simp)
  let D := J.restrOpen V ho
  have hm (z : E) (hz : z ∈ D.source) := hV hz.2
  refine ⟨⟨D,fun z _ => flatten_height he hP f N z,?_,?_,?_⟩,
    ⟨hs.mem_toOpenPartialHomeomorph_source hL' (by simp),hxV⟩,fun _ hz => (hm _ hz).2⟩
  · intro z hz
    obtain ⟨⟨⟨⟨_,hfz⟩,hnz⟩,htz⟩,_⟩ := hm z hz
    exact flatten_smooth e P hfz hnz htz
  · exact fun z hz => (hm z hz).1.1.1.1
  · intro z hz hz'
    obtain ⟨⟨⟨⟨_,hfz⟩,hnz⟩,htz⟩,_⟩ := hm z hz
    exact flatten_normal e P hfz hnz htz hz'

end

end Dar.Forms.Halfspace
