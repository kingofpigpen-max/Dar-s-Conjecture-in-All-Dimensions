module

public import Dar.EllipsoidDisk
public import PaperLib.Geometry.Convex.MixedVolume.SubspaceDecomposition

@[expose] public section

/-!
# Factorization of the mixed volume with a disk of codimension two

The two complementary arguments become orthogonal projections onto
the plane. Reversing the list of arguments puts the disk first in
the subspace formula.
-/

open MeasureTheory Metric Set ConvexBody Filter Topology Convex
open scoped RealInnerProductSpace Pointwise ENNReal

namespace Dar.Boundary.Ellipsoid
open Competitor

variable {k : ℕ} (V : Submodule ℝ (E (k+2))) (e : Vᗮ ≃ₗᵢ[ℝ] E 2)
  (K L : ConvexBody (E (k+2)))

noncomputable def planeMap : E (k+2) →L[ℝ] E 2 :=
  e.toContinuousLinearEquiv.toContinuousLinearMap.comp Vᗮ.orthogonalProjectionOnto

theorem image_projection (K : ConvexBody (E (k+2))) :
    e '' ((Subtype.val : Vᗮ → E (k+2)) ⁻¹' (Vᗮ.starProjection '' (K : Set (E (k+2))))) =
      (K.map (planeMap V e) : Set (E 2)) := by
  rw [coe_map]
  ext y
  constructor
  · rintro ⟨v,⟨x,hx,hv⟩,rfl⟩
    exact ⟨x,hx,congrArg e (Subtype.ext hv)⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨Vᗮ.orthogonalProjectionOnto x,⟨x,hx,rfl⟩,rfl⟩

theorem disk_subset : (body V.starProjection : Set (E (k+2))) ⊆ V := by
  rw [disk,coe_map]
  rintro _ ⟨x,_,rfl⟩
  exact V.starProjection_apply_mem x

noncomputable def diskVolume : ℝ :=
  volume.real ((Subtype.val : V → E (k+2)) ⁻¹' (body V.starProjection : Set (E (k+2))))

theorem diskVolume_pos : 0 < diskVolume V := by
  have hs : Metric.ball (0 : V) 1 ⊆
      (Subtype.val : V → E (k+2)) ⁻¹' (body V.starProjection : Set (E (k+2))) := by
    intro x hx
    rw [disk,coe_map]
    exact ⟨x.val,by rw [coe_unitBall]; exact ball_subset_closedBall hx,
      Submodule.starProjection_eq_self_iff.mpr x.property⟩
  have ht : (Subtype.val : V → E (k+2)) ⁻¹' (body V.starProjection : Set (E (k+2))) ⊆
      Metric.closedBall (0 : V) 1 := by
    rw [disk,coe_map,coe_unitBall]
    rintro x ⟨y,hy,hx⟩
    rw [Metric.mem_closedBall,dist_zero_right,← Submodule.norm_coe,← hx]
    exact (V.norm_starProjection_apply_le y).trans (by simpa using hy)
  exact ENNReal.toReal_pos ((measure_ball_pos volume (0 : V) zero_lt_one).trans_le
    (measure_mono hs)).ne' (measure_ne_top_of_subset ht (isCompact_closedBall _ _).measure_lt_top.ne)

private theorem reverse_args (D : ConvexBody (E (k+2))) :
    (Fin.cons (L : Set (E (k+2))) (fun i : Fin (k+1) =>
      (Function.update (fun _ => D) 0 K i : Set (E (k+2))))) ∘ Fin.revPerm =
      Sum.elim (fun _ : Fin k => (D : Set (E (k+2))))
        (fun i : Fin 2 => if i = 0 then (K : Set (E (k+2))) else L) ∘ finSumFinEquiv.symm := by
  funext i
  obtain ⟨j,rfl⟩ := (finSumFinEquiv (m := k) (n := 2)).surjective i
  rw [Function.comp_apply,Function.comp_apply,Equiv.symm_apply_apply,Fin.revPerm_apply]
  rcases j with j|j
  · rw [finSumFinEquiv_apply_left,show (j.castAdd 2).rev = j.rev.succ.succ by
      ext; simp only [Fin.val_rev,Fin.val_castAdd,Fin.val_succ]; omega]
    simp
  · rw [finSumFinEquiv_apply_right]
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
    · rw [show (Fin.natAdd k (0 : Fin 2)).rev = (0 : Fin (k+1)).succ by
        ext; simp]
      simp
    · rw [show (Fin.natAdd k (1 : Fin 2)).rev = 0 by ext; simp]
      simp

theorem disk_factor (hv : Module.finrank ℝ V = k) :
    ((k+2).choose k : ℝ) *
      mixedVolume (Fin.cons (L : Set (E (k+2))) (fun i : Fin (k+1) =>
        (Function.update (fun _ => body V.starProjection) 0 K i : Set (E (k+2))))) =
    diskVolume V * mixedVolume
      (Fin.cons (K.map (planeMap V e) : Set (E 2))
        (fun _ : Fin 1 => (L.map (planeMap V e) : Set (E 2)))) := by
  let D := body V.starProjection
  let B := fun i : Fin 2 => if i = 0 then (K : Set (E (k+2))) else L
  have hc : ∀ j, Convex ℝ (B j) := by intro j; unfold B; split <;> exact ConvexBody.convex _
  have hp : ∀ j, IsCompact (B j) := by intro j; unfold B; split <;> exact ConvexBody.isCompact _
  have hn : ∀ j, (B j).Nonempty := by intro j; unfold B; split <;> exact ConvexBody.nonempty _
  rw [← mixedVolume_comp_equiv _ Fin.revPerm,reverse_args,
    choose_mul_mixedVolume_sumElim_eq_of_subset V hv _ B (fun _ => D.convex)
      (fun _ => D.isCompact) (fun _ => D.nonempty) (fun _ => disk_subset V) hc hp hn,
    subspaceMixedVolume_const V hv D.convex D.isCompact D.nonempty (disk_subset V),
    subspaceMixedVolume_eq_of_linearIsometryEquiv _ e]
  congr 2
  funext i
  fin_cases i
  · simpa [B] using image_projection V e K
  · simpa [B] using image_projection V e L

end Dar.Boundary.Ellipsoid
