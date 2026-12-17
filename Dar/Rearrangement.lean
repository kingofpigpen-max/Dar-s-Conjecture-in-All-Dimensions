module

public import Dar.WidthChoice
public import Dar.Cylinder
public import Dar.Disintegration
public import Dar.SchwarzFiber

@[expose] public section

/-!
# Rearrangements preserving all fiber volumes

The maximal intersection is computed in a cylinder. Consequently
preservation of the section volumes of the second body bounds every
translated intersection of the rearranged pair. Equality of the sum
volumes then follows from the definition of the infimum.
-/

open MeasureTheory Set ConvexBody
open scoped Pointwise

namespace Dar.Schwarz
open Competitor Selection

variable {n r : ℕ} {K L C X Y Z : ConvexBody (E n)} {P : Bodies n} {w : ℝ}
variable {μ ν : Measure (U n)} {T : E n →L[ℝ] E r}

def Equisectional (W : Submodule ℝ (E n)) (X K : ConvexBody (E n)) : Prop :=
  ∀ x : Wᗮ, volume (fiber W (X : Set (E n)) x) = volume (fiber W (K : Set (E n)) x)

theorem Equisectional.volume_eq {W : Submodule ℝ (E n)} (he : Equisectional W X K) :
    volume.real (X : Set (E n)) = volume.real (K : Set (E n)) := by
  rw [Measure.real,Measure.real,volume_by_sections W X.isCompact.measurableSet,
    volume_by_sections W K.isCompact.measurableSet]
  exact congrArg ENNReal.toReal (lintegral_congr he)

theorem Equisectional.cylinder (he : Equisectional (LinearMap.ker T.toLinearMap) Y L)
    (A : Set (E r)) (hA : IsCompact A) (z : E n) :
    volume ((z +ᵥ (Y : Set (E n))) ∩ T ⁻¹' A) = volume ((z +ᵥ (L : Set (E n))) ∩ T ⁻¹' A) :=
  volume_cylinder_eq T Y.isCompact.measurableSet L.isCompact.measurableSet he hA.measurableSet z

private theorem maximum (sel : Selected w P K L C T) (hn : 2 ≤ n)
    (hw : 1/2 < w) (hw' : w < 1) (hc : Contacts K L C μ ν)
    (hX : T '' (K : Set (E n)) = T '' (X : Set (E n)))
    (he : Equisectional (LinearMap.ker T.toLinearMap) Y L) (z : E n) :
    volume.real ((X : Set (E n)) ∩ (z +ᵥ (Y : Set (E n)))) ≤ 1 := by
  have := hc.finite
  have hf := (sel.position.admissible_iff (by omega) hw hw' sel.minimum hc T).1.mp sel.admissible
  have hm := (sel.position.cylinder hn hc T hf.support).2 z
  let A := T '' (K : Set (E n))
  have hA : IsCompact A := K.isCompact.image T.continuous
  have hi : (X : Set (E n)) ⊆ T ⁻¹' A := by
    unfold A
    rw [hX]
    exact subset_preimage_image T _
  rw [inter_comm]
  apply le_trans (measureReal_mono (inter_subset_inter (Subset.refl _) hi)
    ((Y.isCompact.vadd z).inter_right (hA.isClosed.preimage T.continuous)).measure_lt_top.ne)
  rw [Measure.real,he.cylinder A hA z]
  exact hm

theorem rearrange (sel : Selected w P K L C T) (hn : 2 ≤ n)
    (hw : 1/2 < w) (hw' : w < 1) (hc : Contacts K L C μ ν)
    (hX : T '' (K : Set (E n)) = T '' (X : Set (E n)))
    (hK : Equisectional (LinearMap.ker T.toLinearMap) X K)
    (hL : Equisectional (LinearMap.ker T.toLinearMap) Y L)
    (hC : Equisectional (LinearMap.ker T.toLinearMap) Z C)
    (hi : (Z : Set (E n)) = (X : Set (E n)) ∩ Y) (h0 : (0 : E n) ∈ interior (Z : Set (E n)))
    (hs : volume.real (↑(X+Y) : Set (E n)) ≤ volume.real (↑(K+L) : Set (E n))) :
    ∃ Q : Bodies n, (model.data w).Minimizer w n Q ∧ Position Q X Y Z := by
  obtain ⟨Q,pos,hq,hm⟩ := euclidean_pair hi h0 (hC.volume_eq.trans sel.position.unit)
    (maximum sel hn hw hw' hc hX hL)
  have hx := pos.left.symm.trans (hK.volume_eq.trans sel.position.left)
  have hy := pos.right.symm.trans (hL.volume_eq.trans sel.position.right)
  have hd : Q.volumes.prodVol = P.volumes.prodVol := congrArg₂ (· * ·) hx hy
  have he : Q.volumes.maxVol = P.volumes.maxVol := hm.trans (Eq.symm sel.minimum.normalized)
  have hv : Q.volumes.sumVol ≤ P.volumes.sumVol := pos.sum.symm.trans_le (hs.trans_eq sel.position.sum)
  refine ⟨Q,⟨hq,hm,le_antisymm ((model.best hw hw' (model.products w hw hw')).lower n
    (by omega) Q) ?_⟩,pos⟩
  rw [sel.minimum.attained]
  change Q.volumes.quotient w n ≤ P.volumes.quotient w n
  rw [DarVolumes.quotient,DarVolumes.quotient,hd,he]
  have hw0 : 0 < w := by linarith
  have hw1 : 0 < 1-w := by linarith
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv (by positivity))
      (Real.rpow_nonneg P.volumes.max_pos.le _)) (Real.rpow_nonneg P.volumes.prod_pos.le _)

end Dar.Schwarz
