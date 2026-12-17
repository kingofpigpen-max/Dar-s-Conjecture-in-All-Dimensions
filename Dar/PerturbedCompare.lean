module

public import Dar.PerturbedBridge
public import Dar.PerturbedCompact

@[expose] public section

/-!
# An upper bound for the perturbed denominator

An upper bound on every translated overlap gives a lower bound for the
competitor's denominator. Comparison of the quotients and Minkowski's
first inequality therefore yield an estimate linear in the enlarged
sum. The estimate remains valid for a nonpositive denominator.
-/

open MeasureTheory Set ConvexBody
open scoped Pointwise

namespace Dar.Perturbed
open Competitor

variable {n : ℕ} {K₀ L₀ K L X Y : ConvexBody (E n)} {w ε m : ℝ}

/-- A maximizing translation and the positive radius of its overlap,
in Euclidean coordinates. -/
theorem exists_max_radius (hn : 0 < n) (hX : (interior (X : Set (E n))).Nonempty)
    (hY : (interior (Y : Set (E n))).Nonempty) :
    ∃ (z : E n) (b : ℝ), 0 < b ∧
      volume.real ((X : Set (E n)) ∩ (z +ᵥ (Y : Set (E n)))) = b^n ∧
      ∀ x : E n, volume.real ((X : Set (E n)) ∩ (x +ᵥ (Y : Set (E n)))) ≤ b^n := by
  let e : E n ≃L[ℝ] Space n := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)
  have hv (S : Set (E n)) : volume.real (e '' S) = volume.real S := by
    have he : MeasurePreserving e volume volume := PiLp.volume_preserving_ofLp (Fin n)
    have ha := he.measure_preimage_emb e.toHomeomorph.toMeasurableEquiv.measurableEmbedding (e '' S)
    rw [Set.preimage_image_eq _ e.injective] at ha
    exact congrArg ENNReal.toReal ha.symm
  have hi (S : Set (E n)) (hiS : (interior S).Nonempty) : (interior (e '' S)).Nonempty := by
    change (interior (e.toHomeomorph '' S)).Nonempty
    rw [← e.toHomeomorph.image_interior]
    exact hiS.image _
  let Q := Bodies.ofSets (e '' (X : Set (E n))) (e '' (Y : Set (E n)))
    (X.isCompact.image e.continuous) (Y.isCompact.image e.continuous)
    (X.convex.linear_image e.toLinearEquiv.toLinearMap)
    (Y.convex.linear_image e.toLinearEquiv.toLinearMap) (hi _ hX) (hi _ hY)
  have he (x : E n) : volume.real ((X : Set (E n)) ∩ (x +ᵥ (Y : Set (E n)))) =
      volume.real (Q.K ∩ shift (e x) Q.L) := by
    rw [← hv,Set.image_inter e.injective]
    change volume.real (e '' (X : Set (E n)) ∩ e '' ((x + ·) '' (Y : Set (E n)))) =
      volume.real (e '' (X : Set (E n)) ∩ ((e x + ·) '' (e '' (Y : Set (E n)))))
    rw [image_image,image_image]
    simp only [map_add]
  obtain ⟨v,hv'⟩ := Q.maximum.1
  refine ⟨e.symm v,Q.M ^ (n : ℝ)⁻¹,Real.rpow_pos_of_pos Q.posM _,?_⟩
  rw [Real.rpow_inv_natCast_pow Q.posM.le hn.ne',he,e.apply_symm_apply]
  exact ⟨hv',fun x => (he x).trans_le (Q.maximum.2 ⟨_,rfl⟩)⟩

theorem Normalized.v_Z_pos (h : Normalized K L) (hn : 0 < n) (ε : ℝ) :
    0 < v (Z ε (K+L)) :=
  ((mul_pos (v_pos h.left) (v_pos h.right)).trans_le (h.coarse hn)).trans_le (v_le_Z _ _)

/-- Comparison with an upper bound for the actual maximal overlap. -/
theorem Minimizer.compare_upper (h : Minimizer w ε K₀ L₀ K L) (hn : 0 < n)
    (hw : 1/2 < w) (hw' : w < 1) (hX : (interior (X : Set (E n))).Nonempty)
    (hY : (interior (Y : Set (E n))).Nonempty) (hm : 0 < m)
    (hmax : ∀ z : E n, volume.real ((X : Set (E n)) ∩ (z +ᵥ (Y : Set (E n)))) ≤ m^n)
    (hp : 0 < T w ε K₀ L₀ X Y m) :
    quotient w ε K₀ L₀ K L 1 ≤ quotient w ε K₀ L₀ X Y m := by
  obtain ⟨z,b,hb,he,hb'⟩ := exists_max_radius hn hX hY
  have hbm : b ≤ m := le_of_pow_le_pow_left₀ hn.ne' hm.le (he.symm.trans_le (hmax z))
  have hle : T w ε K₀ L₀ X Y m ≤ T w ε K₀ L₀ X Y b := by
    unfold T
    refine sub_le_sub ?_ le_rfl
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hb hbm (by linarith))
      (Real.rpow_nonneg (mul_nonneg (v_nonneg X) (v_nonneg Y)) _)
  apply (h.compare hn X Y z hb he hb' (hp.trans_le hle)).trans
  have hc : 0 < c w :=
    mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_pos_of_pos (by linarith) _)
  exact div_le_div_of_nonneg_left (mul_nonneg hc.le (v_nonneg _)) hp hle

/-- After cross multiplication no sign condition is needed on the
denominator of the competitor. -/
theorem Minimizer.compare_radius (h : Minimizer w ε K₀ L₀ K L) (hn : 0 < n)
    (hw : 1/2 < w) (hw' : w < 1) (hX : (interior (X : Set (E n))).Nonempty)
    (hY : (interior (Y : Set (E n))).Nonempty) (hm : 0 < m)
    (hmax : ∀ z : E n, volume.real ((X : Set (E n)) ∩ (z +ᵥ (Y : Set (E n)))) ≤ m^n) :
    v (Z ε (K+L)) * T w ε K₀ L₀ X Y m ≤ v (Z ε (X+Y)) * T w ε K₀ L₀ K L 1 := by
  rcases le_or_gt (T w ε K₀ L₀ X Y m) 0 with ht | ht
  · exact (mul_nonpos_of_nonneg_of_nonpos (v_nonneg _) ht).trans
      (mul_nonneg (v_nonneg _) h.positive.le)
  · have hc : 0 < c w :=
      mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_pos_of_pos (by linarith) _)
    have hu := h.compare_upper hn hw hw' hX hY hm hmax ht
    rw [quotient,quotient,div_le_div_iff₀ h.positive ht,mul_assoc,mul_assoc] at hu
    exact le_of_mul_le_mul_left hu hc

/-- The comparison needed for the boundary variation. Its right-hand
side is linear in the enlarged sum, even when the maximizing translate
of the competitor moves. -/
theorem Minimizer.compare_first (h : Minimizer w ε K₀ L₀ K L) (hn : 2 ≤ n)
    (hw : 1/2 < w) (hw' : w < 1) (hX : (interior (X : Set (E n))).Nonempty)
    (hY : (interior (Y : Set (E n))).Nonempty) (hm : 0 < m)
    (hmax : ∀ z : E n, volume.real ((X : Set (E n)) ∩ (z +ᵥ (Y : Set (E n)))) ≤ m^n) :
    T w ε K₀ L₀ X Y m ≤ T w ε K₀ L₀ K L 1 / volume.real (Z ε (K+L) : Set (E n)) *
      first (Z ε (K+L)) (Z ε (X+Y)) := by
  have hn' : 0 < n := by omega
  have hZ := h.toNormalized.v_Z_pos hn' ε
  rw [← v_pow hn',div_mul_eq_mul_div,le_div_iff₀ (pow_pos hZ n)]
  have hr := h.compare_radius hn' hw hw' hX hY hm hmax
  calc
    _ = v (Z ε (K+L)) ^ (n-1) * (v (Z ε (K+L)) * T w ε K₀ L₀ X Y m) := by
      rw [← mul_assoc,← pow_succ,Nat.sub_add_cancel hn',mul_comm]
    _ ≤ v (Z ε (K+L)) ^ (n-1) * (v (Z ε (X+Y)) * T w ε K₀ L₀ K L 1) :=
      mul_le_mul_of_nonneg_left hr (pow_nonneg hZ.le _)
    _ ≤ _ := by
      rw [← mul_assoc,mul_comm _ (T w ε K₀ L₀ K L 1)]
      exact mul_le_mul_of_nonneg_left (minkowski hn _ _) h.positive.le

end Dar.Perturbed
