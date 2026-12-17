module

public import Dar.Wulff
public import PaperLib.Geometry.Convex.MixedVolume.CauchyProjection

@[expose] public section

/-!
# The anisotropic perimeter of convex sets

The right derivative is the first mixed coefficient of the volume
polynomial. Homogeneity in the two arguments identifies the normalized
perimeter in the Wulff estimate for bodies of arbitrary volumes.
-/

open Set MeasureTheory ConvexBody
open scoped Pointwise

namespace Dar

variable {n : ℕ}

/-- The right derivative of the volume of the Minkowski sum. -/
noncomputable def anisotropicPerimeter (K L : Set (Space n)) : ℝ :=
  derivWithin (fun t : ℝ => volume.real (K + t • L)) (Ici 0) 0

namespace Bodies

local notation "E" n:max => EuclideanSpace ℝ (Fin n)

private theorem firstMixed_eq (hn : 1 ≤ n) (K L : Set (Space n))
    (X Y : ConvexBody (E n)) (hx : (X : Set (E n)) = WithLp.toLp 2 '' K)
    (hy : (Y : Set (E n)) = WithLp.toLp 2 '' L) :
    firstMixed K L = mixedVolume (fun i : Fin n => if i.val < n-1 then X else Y) := by
  rw [firstMixed,← hx,← hy,Convex.mixedVolumePair_comm hn,Convex.mixedVolumePair_def,
    mixedVolume_eq_convex_mixedVolume]
  simp only [apply_ite SetLike.coe]

private theorem scaled_coeff (hn : 1 ≤ n) (X Y : ConvexBody (E n))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    mixedVolume (fun i : Fin n => if i.val < n-1 then a • X else b • Y) =
      a^(n-1) * b * mixedVolume (fun i : Fin n => if i.val < n-1 then X else Y) := by
  let c := fun i : Fin n => if i.val < n-1 then a else b
  have hc (i : Fin n) : 0 ≤ c i := by unfold c; split <;> assumption
  have he : (∏ i, c i) = a^(n-1) * b := by
    cases n with
    | zero => omega
    | succ j =>
      rw [Fin.prod_univ_castSucc]
      simp [c]
  rw [← he,← mixedVolume_smul _ hc]
  congr 1
  funext i
  unfold c
  split <;> rfl

/-- The derivative formula and homogeneity for the first mixed volume. -/
theorem first_variation (P : Bodies n) (hn : 1 ≤ n) :
    HasDerivWithinAt (fun t : ℝ => volume.real (P.K + t • P.L))
      ((n:ℝ) * firstMixed P.K P.L) (Ici 0) 0 ∧
    ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      firstMixed (a • P.K) (b • P.L) = a^(n-1) * b * firstMixed P.K P.L := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm
  let X : ConvexBody (E n) :=
    ⟨e '' P.K,P.convexK.linear_image e.toLinearEquiv.toLinearMap,P.compactK.image e.continuous,
      (P.intK.mono interior_subset).image _⟩
  let Y : ConvexBody (E n) :=
    ⟨e '' P.L,P.convexL.linear_image e.toLinearEquiv.toLinearMap,P.compactL.image e.continuous,
      (P.intL.mono interior_subset).image _⟩
  rw [firstMixed_eq hn P.K P.L X Y rfl rfl]
  constructor
  · have he (t : ℝ) (ht : t ∈ Ici (0:ℝ)) :
        volume.real (P.K + t • P.L) = volume.real (↑(X + max t 0 • Y) : Set (E n)) := by
      have hm : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp (Fin n)
      have hv := hm.measure_preimage_emb e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
        (e '' (P.K + t • P.L))
      rw [preimage_image_eq _ e.injective,Set.image_add e,
        Set.image_smul_comm e t P.L (map_smul e t)] at hv
      rw [max_eq_left (show 0 ≤ t from ht),coe_add,coe_smul]
      exact congrArg ENNReal.toReal hv
    exact (hasDerivWithinAt_volume_real_add_smul hn X Y).congr he (he 0 le_rfl)
  · intro a b ha hb
    refine (firstMixed_eq hn _ _ (a • X) (b • Y) ?_ ?_).trans (scaled_coeff hn X Y ha hb)
    · rw [coe_smul]
      exact (Set.image_smul_comm e a P.K (map_smul e a)).symm
    · rw [coe_smul]
      exact (Set.image_smul_comm e b P.L (map_smul e b)).symm

theorem perimeter_eq (P : Bodies n) (hn : 1 ≤ n) :
    anisotropicPerimeter P.K P.L = (n:ℝ) * firstMixed P.K P.L :=
  (P.first_variation hn).1.derivWithin (uniqueDiffWithinAt_Ici 0)

theorem normalized_perimeter (P : Bodies n) (hn : 1 ≤ n) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    anisotropicPerimeter P.K P.L / ((n:ℝ) * a^(n-1) * b) =
      firstMixed (a⁻¹ • P.K) (b⁻¹ • P.L) := by
  have h : (n:ℝ) ≠ 0 := by positivity
  rw [P.perimeter_eq hn,(P.first_variation hn).2 _ _ (by positivity) (by positivity),inv_pow]
  field_simp

end Bodies
end Dar
