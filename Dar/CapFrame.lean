module

public import Dar.CapLimits
public import Dar.WidthFrame
public import Dar.SelectionMatrix

@[expose] public section

/-!
# Frames for pairs of caps

Apply a maximal determinant frame to the sum of the two caps after
centering them at a common point. Rescaling the frame gives the
reciprocal of the prescribed volume fraction as its absolute Jacobian.
A bound on the normalized sum volume keeps both bodies in a fixed
compact set in the new coordinates.
-/

open MeasureTheory Set Filter Topology ConvexBody
open scoped Pointwise

namespace Dar.Cut
open Competitor WidthFrame

variable {n : ℕ} {K L C : ConvexBody (E n)} {P : Bodies n}
variable {u : U n} {p : Ioo (0 : ℝ) 1} {pos : Position P K L C}

/-- A normalized affine image. -/
noncomputable def frame (e : E n ≃L[ℝ] E n) (a : E n) (X : ConvexBody (E n)) :=
  a +ᵥ X.map e.toContinuousLinearMap

theorem frame_set (e : E n ≃L[ℝ] E n) (a : E n) (X : ConvexBody (E n)) :
    (frame e a X : Set (E n)) = a +ᵥ (e '' (X : Set (E n))) := by
  rw [frame,coe_vadd,coe_map]
  rfl

theorem frame_sum (e : E n ≃L[ℝ] E n) (a : E n) (X Y : ConvexBody (E n)) :
    frame e a X + frame e a Y = frame e (a+a) (X+Y) := by
  unfold frame
  rw [Selection.sum_translate]
  congr 1
  apply ConvexBody.ext
  rw [coe_add,coe_map,coe_map,coe_map,coe_add,Set.image_add]

theorem frame_inter (A : CutPiece pos u p) (e : E n ≃L[ℝ] E n) (a : E n) :
    (frame e a A.Z : Set (E n)) =
      (frame e a A.X : Set (E n)) ∩ (frame e a (A.z +ᵥ A.Y) : Set (E n)) := by
  rw [frame_set,frame_set,frame_set,A.inter,coe_vadd,image_inter e.injective,vadd_set_inter]

theorem frame_volume {e : E n ≃L[ℝ] E n} (a : E n) (X : ConvexBody (E n))
    (he : ∀ S : Set (E n), volume.real (e '' S) = volume.real S / p.val) :
    volume.real (frame e a X : Set (E n)) = volume.real (X : Set (E n)) / p.val := by
  rw [frame_set,Measure.real,measure_vadd]
  exact he _

theorem frame_maximum (A : CutPiece pos u p) {e : E n ≃L[ℝ] E n} (a z : E n)
    (he : ∀ S : Set (E n), volume.real (e '' S) = volume.real S / p.val) :
    volume.real ((frame e a A.X : Set (E n)) ∩ (z +ᵥ (frame e a (A.z +ᵥ A.Y) : Set (E n)))) ≤
      A.Q.M / p.val := by
  rw [frame_set,frame_set,vadd_comm z a,← vadd_set_inter,Measure.real,measure_vadd]
  have hz : z +ᵥ (e '' (↑(A.z +ᵥ A.Y) : Set (E n))) =
      e '' ((e.symm z + A.z) +ᵥ (A.Y : Set (E n))) := by
    rw [coe_vadd,image_vadd_distrib,← add_vadd,image_vadd_distrib,map_add,e.apply_symm_apply]
  rw [hz,← image_inter e.injective,← Measure.real,he]
  exact div_le_div_of_nonneg_right (A.maximum _) p.property.1.le

private theorem round_scaled (hn : 0 < n) (b : ℝ) :
    ∃ D : Set (E n), IsCompact D ∧
      ∀ (W : ConvexBody (E n)) (q : ℝ), 0 < q → (0 : E n) ∈ interior (W : Set (E n)) →
        volume.real (W : Set (E n)) / q ≤ b →
        ∃ e : E n ≃L[ℝ] E n, (∀ S : Set (E n), volume.real (e '' S) = volume.real S / q) ∧
          e '' (W : Set (E n)) ⊆ D := by
  obtain ⟨δ,hδ,hr⟩ := exists_round_image hn
  let R := max 1 (b / δ)
  have hR : 1 ≤ R := le_max_left _ _
  refine ⟨(coord n).symm '' Metric.closedBall (0 : Space n) R,
    (isCompact_closedBall 0 R).image (coord n).symm.continuous, ?_⟩
  intro W q hq h0 hb
  let S := coord n '' (W : Set (E n))
  have hi : (interior S).Nonempty := coord_interior ⟨0,h0⟩
  have hzero : 0 ∈ S := ⟨0,interior_subset h0,map_zero _⟩
  obtain ⟨f,hf,hf'⟩ := hr S (W.isCompact.image (coord n).continuous)
    (W.convex.linear_image (coord n).toLinearEquiv.toLinearMap) hi hzero
  let d := |LinearMap.det (f : Space n →ₗ[ℝ] Space n)|
  have hfvol (X : Set (Space n)) : volume.real (f '' X) = d * volume.real X := by
    rw [Measure.real,Measure.addHaar_image_continuousLinearEquiv,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _)]
    rfl
  rw [hfvol,show volume.real S = volume.real (W : Set (E n)) from coord_volume _] at hf
  have hd := pos_of_mul_pos_left (hδ.trans_le hf) measureReal_nonneg
  let t := (d*q)⁻¹ ^ (n:ℝ)⁻¹
  have ht : 0 < t := Real.rpow_pos_of_pos (by positivity) _
  have ht' : t ^ n = (d*q)⁻¹ := Real.rpow_inv_natCast_pow (by positivity) hn.ne'
  have htR : t ≤ R := by
    apply le_of_pow_le_pow_left₀ hn.ne' (zero_le_one.trans hR)
    rw [ht']
    refine le_trans ?_ (le_self_pow₀ hR hn.ne')
    refine le_trans ?_ (le_max_right _ _)
    rw [inv_le_iff_one_le_mul₀ (mul_pos hd hq),mul_comm,← mul_div_assoc,one_le_div hδ]
    refine hf.trans ?_
    convert mul_le_mul_of_nonneg_left ((div_le_iff₀ hq).mp hb) hd.le using 1
    ring
  let g := (LinearEquiv.smulOfNeZero ℝ (Space n) t ht.ne').toContinuousLinearEquiv
  let e := (((coord n).trans f).trans g).trans (coord n).symm
  have he (X : Set (E n)) : e '' X = (coord n).symm '' (t • (f '' (coord n '' X))) := by
    change e '' X = (coord n).symm '' (g '' (f '' (coord n '' X)))
    simp only [image_image]
    rfl
  refine ⟨e,?_,?_⟩
  · intro X
    rw [he,← coord_volume,coord_symm_image,volume_real_dilate _ ht.le,ht',hfvol,coord_volume]
    field_simp
  · rw [he]
    apply image_mono
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    change t • f x ∈ Metric.closedBall (0 : Space n) R
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg ht.le]
    exact (mul_le_of_le_one_right ht.le (hf' x hx)).trans htR

private theorem sum_volume (A : CutPiece pos u p) (a : E n) :
    volume.real (↑((a +ᵥ A.X) + (a +ᵥ (A.z +ᵥ A.Y))) : Set (E n)) = A.Q.volumes.sumVol := by
  have hh : A.X + (A.z +ᵥ A.Y) = A.z +ᵥ (A.X + A.Y) := by
    simpa only [zero_vadd,zero_add] using Selection.sum_translate 0 A.z A.X A.Y
  rw [Selection.sum_translate,hh,A.sum,coe_vadd,coe_vadd,Measure.real,measure_vadd,
    measure_vadd]
  rfl

/-- A single compact set suffices for all pairs with the same upper
bound on the normalized sum volume. -/
theorem cap_frames (hn : 0 < n) (b : ℝ) :
    ∃ D : Set (E n), IsCompact D ∧
      ∀ {u : U n} {p : Ioo (0 : ℝ) 1} (A : CutPiece pos u p),
        A.Q.volumes.sumVol / p.val ≤ b →
        ∃ (e : E n ≃L[ℝ] E n) (a : E n),
          (∀ S : Set (E n), volume.real (e '' S) = volume.real S / p.val) ∧
          (frame e a A.X : Set (E n)) ⊆ D ∧ (frame e a (A.z +ᵥ A.Y) : Set (E n)) ⊆ D := by
  obtain ⟨D,hD,hr⟩ := round_scaled hn b
  refine ⟨D,hD,?_⟩
  intro u p A hb
  obtain ⟨x,hx⟩ := A.inside
  have hz : (0 : E n) ∈ interior (↑(-x +ᵥ A.Z) : Set (E n)) := by
    rw [coe_vadd,interior_vadd]
    exact mem_vadd_set.mpr ⟨x,hx,neg_add_cancel _⟩
  let X := -x +ᵥ A.X
  let Y := -x +ᵥ (A.z +ᵥ A.Y)
  have hi : (0 : E n) ∈ interior (X : Set (E n)) ∩ interior (Y : Set (E n)) := by
    unfold X Y
    rwa [← interior_inter,coe_vadd,coe_vadd,← vadd_set_inter,coe_vadd,← A.inter,
      ← coe_vadd]
  have hX : (X : Set (E n)) ⊆ ↑(X+Y) := by
    rw [coe_add]
    exact fun v hv => ⟨v,hv,0,interior_subset hi.2,add_zero v⟩
  have hY : (Y : Set (E n)) ⊆ ↑(X+Y) := by
    rw [coe_add]
    exact fun v hv => ⟨0,interior_subset hi.1,v,hv,zero_add v⟩
  obtain ⟨e,he,hd⟩ := hr (X+Y) p.val p.property.1 (interior_mono hX hi.1)
    (by rw [show volume.real (↑(X+Y) : Set (E n)) = _ from sum_volume A (-x)]; exact hb)
  refine ⟨e,e (-x),he,?_,?_⟩
  · rw [frame_set,← image_vadd_distrib,← coe_vadd]
    exact (image_mono hX).trans hd
  · rw [frame_set,← image_vadd_distrib,← coe_vadd]
    exact (image_mono hY).trans hd

end Dar.Cut
