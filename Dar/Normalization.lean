module

public import Dar.Attainment
public import Dar.Dilation

@[expose] public section

/-!
# Changes of coordinates for the minimum problem

Separate translations put an optimal intersection at the origin.
A common linear isomorphism multiplies the overlap and the sum volume
by the same factor and leaves the quotient unchanged.
-/

open MeasureTheory Set
open scoped Pointwise

namespace Dar.Bodies

variable {n : ℕ}

private theorem shift_volume (x : Space n) (S : Set (Space n)) :
    volume.real (shift x S) = volume.real S := by
  rw [Measure.real, shift, image_add_left, measure_preimage_add]
  rfl

private theorem shift_twice (x y : Space n) (S : Set (Space n)) :
    shift x (shift y S) = shift (x + y) S := by
  simp only [shift, image_image, add_assoc]

private theorem shift_inter (x : Space n) (S T : Set (Space n)) :
    shift x S ∩ shift x T = shift x (S ∩ T) :=
  (Set.image_inter (add_right_injective x)).symm

private theorem shift_sum (x y : Space n) (S T : Set (Space n)) :
    shift x S + shift y T = shift (x + y) (S + T) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨_, ⟨s, hs, rfl⟩, _, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨s + t, add_mem_add hs ht, add_add_add_comm _ _ _ _⟩
  · rintro _ ⟨_, ⟨s, hs, t, ht, rfl⟩, rfl⟩
    exact ⟨x + s, ⟨s, hs, rfl⟩, y + t, ⟨t, ht, rfl⟩, add_add_add_comm _ _ _ _⟩

private theorem shift_interior (x : Space n) {S : Set (Space n)}
    (hi : (interior S).Nonempty) : (interior (shift x S)).Nonempty := by
  change (interior (x +ᵥ S)).Nonempty
  rw [interior_vadd]
  exact hi.image _

/-- Move a point of an optimal intersection to zero. -/
theorem exists_centered (P : Bodies n) (w : ℝ) :
    ∃ Q : Bodies n, (0 : Space n) ∈ Q.K ∩ Q.L ∧ volume.real (Q.K ∩ Q.L) = Q.M ∧
      Q.volumes.quotient w n = P.volumes.quotient w n := by
  obtain ⟨z, hz⟩ := P.maximum.1
  change volume.real (P.K ∩ shift z P.L) = P.M at hz
  obtain ⟨a, ha, ha'⟩ : (P.K ∩ shift z P.L).Nonempty := by
    by_contra hem
    rw [Set.not_nonempty_iff_eq_empty.mp hem, measureReal_empty] at hz
    exact P.posM.ne' hz.symm
  let x := -a
  let y := x + z
  let Q := ofSets (shift x P.K) (shift y P.L)
    (P.compactK.image (continuous_const.add continuous_id))
    (P.compactL.image (continuous_const.add continuous_id))
    (P.convexK.translate x) (P.convexL.translate y)
    (shift_interior x P.intK) (shift_interior y P.intL)
  have he : Q.K ∩ Q.L = shift x (P.K ∩ shift z P.L) := by
    change shift x P.K ∩ shift (x + z) P.L = _
    rw [← shift_twice, shift_inter]
  have hp : volume.real (Q.K ∩ Q.L) = P.M := by rw [he, shift_volume, hz]
  have hm : Q.M = P.M := by
    apply Q.maximum.unique
    refine ⟨⟨0, ?_⟩, ?_⟩
    · simpa only [shift, zero_add, image_id', Function.id_def] using hp
    rintro _ ⟨u, rfl⟩
    change volume.real (shift x P.K ∩ shift u (shift (x + z) P.L)) ≤ P.M
    rw [shift_twice, add_left_comm u x, ← shift_twice, shift_inter, shift_volume]
    exact P.maximum.2 ⟨u + z, rfl⟩
  refine ⟨Q, ?_, hp.trans hm.symm, ?_⟩
  · rw [he]
    exact ⟨a, ⟨ha, ha'⟩, neg_add_cancel a⟩
  have hs : volume.real (Q.K + Q.L) = volume.real (P.K + P.L) := by
    change volume.real (shift x P.K + shift y P.L) = _
    rw [shift_sum, shift_volume]
  have hk : volume.real Q.K = volume.real P.K := shift_volume _ _
  have hl : volume.real Q.L = volume.real P.L := shift_volume _ _
  simp only [DarVolumes.quotient, volumes, hm, hs, hk, hl]

private theorem image_interior (e : Space n ≃L[ℝ] Space n) {S : Set (Space n)}
    (hi : (interior S).Nonempty) : (interior (e '' S)).Nonempty := by
  change (interior (e.toHomeomorph '' S)).Nonempty
  rw [← e.toHomeomorph.image_interior]
  exact hi.image _

private theorem image_shift (e : Space n ≃L[ℝ] Space n) (x : Space n) (S : Set (Space n)) :
    shift (e x) (e '' S) = e '' shift x S := by
  simp only [shift, image_image, map_add]

private theorem scaled_quotient (P Q : Bodies n) {c : ℝ} (hc : 0 < c) (w : ℝ)
    (hs : Q.volumes.sumVol = c * P.volumes.sumVol)
    (hm : Q.volumes.maxVol = c * P.volumes.maxVol)
    (hp : Q.volumes.prodVol = c ^ 2 * P.volumes.prodVol) :
    Q.volumes.quotient w n = P.volumes.quotient w n := by
  have he : c * c ^ (2 * w - 1) = (c ^ 2) ^ w := by
    rw [← Real.rpow_natCast_mul hc.le,
      show (↑(2 : ℕ) : ℝ) * w = 1 + (2 * w - 1) by push_cast; ring,
      Real.rpow_add hc, Real.rpow_one]
  rw [DarVolumes.quotient, DarVolumes.quotient, hs, hm, hp,
    Real.mul_rpow hc.le P.volumes.max_pos.le, Real.mul_rpow (sq_nonneg c) P.volumes.prod_pos.le,
    ← he]
  have h1 := Real.rpow_pos_of_pos hc (2 * w - 1)
  have h2 := Real.rpow_pos_of_pos P.volumes.prod_pos w
  field_simp

/-- Transport a pair in maximum position by a common linear isomorphism. -/
theorem exists_linear_image (P : Bodies n) (w : ℝ)
    (hp : volume.real (P.K ∩ P.L) = P.M) (e : Space n ≃L[ℝ] Space n)
    {c : ℝ} (hc : 0 < c)
    (hv : ∀ S : Set (Space n), volume.real (e '' S) = c * volume.real S) :
    ∃ Q : Bodies n, Q.K = e '' P.K ∧ Q.L = e '' P.L ∧
      volume.real (Q.K ∩ Q.L) = Q.M ∧ Q.M = c * P.M ∧
      Q.volumes.quotient w n = P.volumes.quotient w n := by
  let Q := ofSets (e '' P.K) (e '' P.L)
    (P.compactK.image e.continuous) (P.compactL.image e.continuous)
    (P.convexK.linear_image e.toLinearEquiv.toLinearMap)
    (P.convexL.linear_image e.toLinearEquiv.toLinearMap)
    (image_interior e P.intK) (image_interior e P.intL)
  have hi : volume.real (Q.K ∩ Q.L) = c * P.M := by
    change volume.real ((e '' P.K) ∩ (e '' P.L)) = _
    rw [← Set.image_inter e.injective, hv, hp]
  have hm : Q.M = c * P.M := by
    apply Q.maximum.unique
    refine ⟨⟨0, ?_⟩, ?_⟩
    · simpa only [shift, zero_add, image_id', Function.id_def] using hi
    rintro _ ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := e.surjective y
    change volume.real ((e '' P.K) ∩ shift (e x) (e '' P.L)) ≤ _
    rw [image_shift, ← Set.image_inter e.injective, hv]
    exact mul_le_mul_of_nonneg_left (P.maximum.2 ⟨x, rfl⟩) hc.le
  refine ⟨Q, rfl, rfl, hi.trans hm.symm, hm, scaled_quotient P Q hc w ?_ hm ?_⟩
  · change volume.real ((e '' P.K) + (e '' P.L)) = _
    rw [← Set.image_add e, hv]
    rfl
  · change volume.real (e '' P.K) * volume.real (e '' P.L) =
      c ^ 2 * (volume.real P.K * volume.real P.L)
    rw [hv, hv]
    ring

/-- A final homothety gives the unit-overlap normalization. -/
theorem exists_unit_overlap (P : Bodies n) (hn : 0 < n) (w : ℝ)
    (hp : volume.real (P.K ∩ P.L) = P.M) :
    ∃ Q : Bodies n, volume.real (Q.K ∩ Q.L) = Q.M ∧ Q.M = 1 ∧
      Q.volumes.quotient w n = P.volumes.quotient w n := by
  let r := P.M⁻¹ ^ (n : ℝ)⁻¹
  have hr : 0 < r := Real.rpow_pos_of_pos (inv_pos.mpr P.posM) _
  let e := (LinearEquiv.smulOfNeZero ℝ (Space n) r hr.ne').toContinuousLinearEquiv
  have hv (S : Set (Space n)) : volume.real (e '' S) = P.M⁻¹ * volume.real S := by
    change volume.real (r • S) = _
    rw [volume_real_dilate S hr.le, show r ^ n = P.M⁻¹ from
      Real.rpow_inv_natCast_pow (inv_pos.mpr P.posM).le hn.ne']
  obtain ⟨Q, _, _, hq, hm, he⟩ := P.exists_linear_image w hp e (inv_pos.mpr P.posM) hv
  exact ⟨Q, hq, hm.trans (inv_mul_cancel₀ P.posM.ne'), he⟩

end Dar.Bodies
