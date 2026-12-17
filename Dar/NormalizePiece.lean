module

public import Dar.EuclideanPair
public import Dar.PureCut
public import Dar.SelectionMatrix

@[expose] public section

/-!
# Normalization of the two pieces

After division by the overlap volume fraction, all three volumes of
a minimizing piece agree with those of the original pair. We keep the
common dilation explicit to transport tests of the contact measures.
-/

open MeasureTheory Set ConvexBody
open scoped Pointwise

namespace Dar.Cut
open Competitor

variable {n : ℕ} {K L C : ConvexBody (E n)} {P : Bodies n} {w t : ℝ}
variable {μ ν : Measure (U n)} {u : U n} {p : Ioo (0 : ℝ) 1} {pos : Position P K L C}

private theorem vol (ht : 0 < t) (a : E n) (X : Set (E n)) :
    volume.real (t • (a +ᵥ X)) = t ^ n * volume.real X := by
  rw [Measure.real,Measure.addHaar_smul_of_nonneg volume ht.le,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg ht.le _),finrank_euclideanSpace_fin,measure_vadd]
  rfl

private theorem normal_inter (ht : 0 < t) (a : E n) (X Y : Set (E n)) :
    t • (a +ᵥ (X ∩ Y)) = (t • (a +ᵥ X)) ∩ (t • (a +ᵥ Y)) := by
  change (t • ·) '' ((a + ·) '' (X ∩ Y)) = _
  rw [image_inter (add_right_injective a),image_inter (smul_right_injective (E n) ht.ne')]
  rfl

private theorem normal_max (ht : 0 < t) (he : t^n * p.val = 1) (a : E n)
    (A : CutPiece pos u p) (hov : A.Q.M = p.val) (v : E n) :
    volume.real ((t • (a +ᵥ (A.X : Set (E n)))) ∩
      (v +ᵥ (t • (a +ᵥ (A.z +ᵥ (A.Y : Set (E n))))))) ≤ 1 := by
  let b := t⁻¹ • v + A.z
  have h : v +ᵥ (t • (a +ᵥ (A.z +ᵥ (A.Y : Set (E n))))) =
      t • (a +ᵥ (b +ᵥ (A.Y : Set (E n)))) := by
    change (v + ·) '' ((t • ·) '' ((a + ·) '' ((A.z + ·) '' (A.Y : Set (E n))))) =
      (t • ·) '' ((a + ·) '' ((b + ·) '' (A.Y : Set (E n))))
    simp only [image_image,b,smul_add,smul_inv_smul₀ ht.ne']
    congr 1
    funext x
    abel
  rw [h,← normal_inter ht,vol ht,← he]
  exact mul_le_mul_of_nonneg_left ((A.maximum b).trans_eq hov) (pow_nonneg ht.le _)

private theorem sum_scaled (ht : 0 < t) (a b : E n) (X Y : ConvexBody (E n)) :
    volume.real (↑(t • (a +ᵥ X) + t • (b +ᵥ Y)) : Set (E n)) =
      t^n * volume.real (↑(X+Y) : Set (E n)) := by
  have hd : t • (a +ᵥ X) + t • (b +ᵥ Y) = t • ((a +ᵥ X) + (b +ᵥ Y)) := by
    apply ConvexBody.ext
    rw [coe_add,coe_smul,coe_smul,coe_smul,coe_add]
    exact (Set.image_add (DistribSMul.toAddMonoidHom (E n) t)).symm
  rw [hd,Selection.sum_translate,coe_smul,coe_vadd,vol ht]

variable {A : CutPiece pos u p}

/-- Recenter and normalize one minimizing piece. -/
theorem OptimalPiece.normalize (ha : OptimalPiece w A μ ν) (hn : 0 < n)
    (hp : (model.data w).Minimizer w n P) :
    ∃ (t : ℝ) (a : E n) (R : Bodies n), 0 < t ∧ t^n * p.val = 1 ∧
      (0 : E n) ∈ interior (↑(a +ᵥ A.Z) : Set (E n)) ∧
      (model.data w).Minimizer w n R ∧
      Position R (t • (a +ᵥ A.X)) (t • (a +ᵥ (A.z +ᵥ A.Y))) (t • (a +ᵥ A.Z)) := by
  let t := p.val⁻¹ ^ (n : ℝ)⁻¹
  have ht : 0 < t := Real.rpow_pos_of_pos (inv_pos.mpr p.property.1) _
  have he : t ^ n * p.val = 1 := by
    unfold t
    rw [Real.rpow_inv_natCast_pow (inv_pos.mpr p.property.1).le hn.ne',inv_mul_cancel₀ p.property.1.ne']
  obtain ⟨x,hx⟩ := A.inside
  let a := -x
  have hi : (0 : E n) ∈ interior (↑(a +ᵥ A.Z) : Set (E n)) := by
    rw [coe_vadd,interior_vadd]
    exact ⟨x,hx,neg_add_cancel x⟩
  have h0 : (0 : E n) ∈ interior (↑(t • (a +ᵥ A.Z)) : Set (E n)) := by
    rw [coe_smul,interior_smul₀ ht.ne']
    exact ⟨0,hi,smul_zero _⟩
  have hu : volume.real (↑(t • (a +ᵥ A.Z)) : Set (E n)) = 1 := by
    rw [coe_smul,coe_vadd,vol ht,A.volume,ha.overlap,he]
  have hz : (↑(t • (a +ᵥ A.Z)) : Set (E n)) =
      (↑(t • (a +ᵥ A.X)) : Set (E n)) ∩ (↑(t • (a +ᵥ (A.z +ᵥ A.Y))) : Set (E n)) := by
    simp only [coe_smul,coe_vadd,A.inter,normal_inter ht]
  obtain ⟨R,hr,hr',hm⟩ := euclidean_pair hz h0 hu (normal_max ht he a A ha.overlap)
  have hX : volume.real R.K = volume.real P.K := by
    rw [← hr.left,coe_smul,coe_vadd,vol ht,A.volX,← mul_assoc,he,one_mul]
  have hY : volume.real R.L = volume.real P.L := by
    rw [← hr.right,vadd_vadd,coe_smul,coe_vadd,vol ht,A.volY,← mul_assoc,he,one_mul]
  have hs : R.volumes.sumVol = P.volumes.sumVol := by
    rw [← hr.sum,vadd_vadd,sum_scaled ht,← A.sum,ha.sum,← mul_assoc,he,one_mul]
  refine ⟨t,a,R,ht,he,hi,⟨hr',hm,?_⟩,hr⟩
  have hp' : R.volumes.prodVol = P.volumes.prodVol := congrArg₂ (· * ·) hX hY
  have hm' : R.volumes.maxVol = P.volumes.maxVol := hm.trans (Eq.symm hp.normalized)
  rw [hp.attained]
  change P.volumes.quotient w n = R.volumes.quotient w n
  rw [DarVolumes.quotient,DarVolumes.quotient,hs,hp',hm']

end Dar.Cut
