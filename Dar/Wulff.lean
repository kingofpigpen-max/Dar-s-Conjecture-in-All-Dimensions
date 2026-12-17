module

public import Dar.Mixed
public import Dar.Perimeter

@[expose] public section

/-!
# The quantitative Wulff estimate

The normalized mixed volume q is V(X[n−1],Y), where X and Y are
the original bodies dilated to volume one. Both q and the asymmetry
are computed from the given sets. The only inequality input is Dar
in the dimension of the sets.
-/

open MeasureTheory Set
open scoped Pointwise symmDiff

namespace Dar.Bodies

variable {n : ℕ}

private noncomputable def euclid : Space n ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm

private theorem volume_euclid (s : Set (Space n)) :
    volume.real (euclid '' s) = volume.real s := by
  have hp : MeasurePreserving (euclid (n := n)) volume volume :=
    PiLp.volume_preserving_toLp (Fin n)
  have he := hp.measure_preimage_emb euclid.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (euclid '' s)
  rw [preimage_image_eq _ euclid.injective] at he
  exact congrArg ENNReal.toReal he.symm

private noncomputable def body (s : Set (Space n)) (hk : IsCompact s) (hc : Convex ℝ s)
    (hi : (interior s).Nonempty) : ConvexBody (EuclideanSpace ℝ (Fin n)) where
  carrier := euclid '' s
  convex' := hc.linear_image euclid.toLinearEquiv.toLinearMap
  isCompact' := hk.image euclid.continuous
  nonempty' := (hi.mono interior_subset).image _

private theorem int_euclid {s : Set (Space n)} (hi : (interior s).Nonempty) :
    (interior (euclid '' s)).Nonempty := by
  change (interior (euclid.toHomeomorph '' s)).Nonempty
  rw [← euclid.toHomeomorph.image_interior]
  exact hi.image _

/-- The mixed volume with one copy of Y and n−1 copies of X. -/
noncomputable def firstMixed (X Y : Set (Space n)) :=
  Convex.mixedVolumePair 1 (WithLp.toLp 2 '' Y) (WithLp.toLp 2 '' X)

theorem mixed_upper (P : Bodies n) (hn : 0 < n) (ha : volume.real P.K = 1)
    (hb : volume.real P.L = 1) :
    1 ≤ firstMixed P.K P.L ∧ volume.real (P.K + P.L) ≤
      (1 + firstMixed P.K P.L) ^ n - firstMixed P.K P.L ^ n + 1 := by
  let X := body P.K P.compactK P.convexK P.intK
  let Y := body P.L P.compactL P.convexL P.intL
  have hv : volume.real (↑(X+Y) : Set (EuclideanSpace ℝ (Fin n))) = volume.real (P.K + P.L) := by
    change volume.real (euclid '' P.K + euclid '' P.L) = _
    rw [← Set.image_add euclid, volume_euclid]
  rw [← hv]
  exact Mixed.upper X Y hn (int_euclid P.intK) (int_euclid P.intL)
    ((volume_euclid P.K).trans ha) ((volume_euclid P.L).trans hb)

/-- Corollary 1.6 for arbitrary volumes, with q the normalized
anisotropic perimeter written as a mixed volume. -/
def WulffStability (P : Bodies n) : Prop :=
  let a := radius volume n P.K
  let b := radius volume n P.L
  let q := firstMixed (a⁻¹ • P.K) (b⁻¹ • P.L)
  let c := 1 - 1 / (2 : ℝ) ^ (n - 1)
  ∃ A : ℝ, IsLeast (range fun z => volume.real (P.K ∆ shift z ((a/b) • P.L)) /
      volume.real P.K) A ∧
    let s := (1 - A/2) ^ (n : ℝ)⁻¹
    (1 - s) ^ 2 / (s * c) ≤ q - 1 ∧
      A ^ 2 / (4 * (n : ℝ) ^ 2 * c) ≤ (1 - s) ^ 2 / (s * c)

theorem wulff_stability (P : Bodies n) (hn : 2 ≤ n) (dar : ∀ Q : Bodies n, Q.Bound) :
    P.WulffStability := by
  let a := radius volume n P.K
  let b := radius volume n P.L
  have hK := P.posM.trans_le P.max_le.1
  have hL := P.posM.trans_le P.max_le.2
  have ha : 0 < a := Real.rpow_pos_of_pos hK _
  have hb : 0 < b := Real.rpow_pos_of_pos hL _
  have haN : a ^ n = volume.real P.K := Real.rpow_inv_natCast_pow hK.le (by omega)
  have hbN : b ^ n = volume.real P.L := Real.rpow_inv_natCast_pow hL.le (by omega)
  have hiK : (interior (a⁻¹ • P.K)).Nonempty := by
    rw [interior_smul₀ (inv_pos.mpr ha).ne']
    exact P.intK.smul_set
  have hiL : (interior (b⁻¹ • P.L)).Nonempty := by
    rw [interior_smul₀ (inv_pos.mpr hb).ne']
    exact P.intL.smul_set
  let Q := ofSets _ _ (P.compactK.smul a⁻¹) (P.compactL.smul b⁻¹)
    (P.convexK.smul a⁻¹) (P.convexL.smul b⁻¹) hiK hiL
  have hX : volume.real Q.K = 1 := by
    change volume.real (a⁻¹ • P.K) = 1
    rw [volume_real_dilate _ (inv_pos.mpr ha).le, inv_pow, haN, inv_mul_cancel₀ hK.ne']
  have hY : volume.real Q.L = 1 := by
    change volume.real (b⁻¹ • P.L) = 1
    rw [volume_real_dilate _ (inv_pos.mpr hb).le, inv_pow, hbN, inv_mul_cancel₀ hL.ne']
  obtain ⟨hq, hm⟩ := Q.mixed_upper (by omega) hX hY
  obtain ⟨hmin, hrest⟩ := Q.perimeter hn (dar Q) hX hY hq hm
  have hmin' := rescaled_minimum ha hb hX hmin
  rw [show a • Q.K = P.K from smul_inv_smul₀ ha.ne' P.K,
    show b • Q.L = P.L from smul_inv_smul₀ hb.ne' P.L] at hmin'
  refine ⟨2 * (1 - Q.M), hmin', ?_⟩
  dsimp only
  rw [show 1 - 2 * (1 - Q.M) / 2 = Q.M by ring]
  exact hrest

theorem planar_wulff_stability (P : Bodies 2) : P.WulffStability :=
  P.wulff_stability (by decide) planar

end Dar.Bodies
