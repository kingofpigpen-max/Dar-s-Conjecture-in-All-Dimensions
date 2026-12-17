module

public import Dar.FirstVariation
public import PaperLib.Geometry.Convex.DualCurvature.Variational
public import Dar.Attainment
public import PaperLib.Geometry.Convex.LpMinkowski.FirstInequality

@[expose] public section

/-!
# Wulff competitors at a maximum intersection

Work on the Euclidean sphere. Only the competitor is transferred back to
product coordinates, where the infimum in the induction is defined.
The maximum of the perturbed overlap can occur at a different translation.
Balance removes this translation from the upper bound.
-/

open MeasureTheory Set Metric Convex Filter Topology
open scoped Pointwise RealInnerProductSpace

namespace Dar.Competitor

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
noncomputable abbrev U (n : ℕ) := sphere (0 : E n) 1

variable {n : ℕ}

noncomputable def h (K : ConvexBody (E n)) (u : U n) := K.innerSupportFun u.val
noncomputable def area (K : ConvexBody (E n)) := lpSurfaceAreaMeasure 1 K
noncomputable def perturb (K : ConvexBody (E n)) (f : U n → ℝ) (t : ℝ) :=
  wulffShape (fun u => h K u + t * f u)

private noncomputable def e : E n ≃L[ℝ] Space n :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)

private theorem image_vol (A : Set (E n)) : volume.real (e '' A) = volume.real A := by
  have hp : MeasurePreserving (e (n := n)) volume volume := PiLp.volume_preserving_ofLp (Fin n)
  have he := hp.measure_preimage_emb e.toHomeomorph.toMeasurableEquiv.measurableEmbedding (e '' A)
  rw [Set.preimage_image_eq _ e.injective] at he
  exact congrArg ENNReal.toReal he.symm

private theorem image_int {A : Set (E n)} (ha : (0 : E n) ∈ interior A) :
    (interior (e '' A)).Nonempty := by
  change (interior (e.toHomeomorph '' A)).Nonempty
  rw [← e.toHomeomorph.image_interior]
  exact ⟨_, 0, ha, rfl⟩

/-- Use the maximizing translate of the perturbed pair, without a
stability or smoothness assumption on the maximizing translation. -/
theorem candidate {A B : Set (E n)} (ha : IsOriginConvexBody A) (hb : IsOriginConvexBody B) :
    ∃ (P : Bodies n) (z : E n) (Z : ConvexBody (E n)),
      P.volumes.prodVol = volume.real A * volume.real B ∧
      P.volumes.sumVol = volume.real (A+B) ∧ P.M = volume.real (Z : Set (E n)) ∧
      (Z : Set (E n)) = A ∩ (z +ᵥ B) := by
  let P := Bodies.ofSets (e '' A) (e '' B) (ha.isCompact.image e.continuous)
    (hb.isCompact.image e.continuous) (ha.convex.linear_image e.toLinearEquiv.toLinearMap)
    (hb.convex.linear_image e.toLinearEquiv.toLinearMap) (image_int ha.zero_mem_interior)
    (image_int hb.zero_mem_interior)
  obtain ⟨v, hv⟩ := P.maximum.1
  let z := e.symm v
  have he : e '' (A ∩ (z +ᵥ B)) = P.K ∩ shift v P.L := by
    rw [Set.image_inter e.injective]
    change e '' A ∩ e '' ((z + ·) '' B) = e '' A ∩ (v + ·) '' (e '' B)
    rw [image_image, image_image]
    simp only [map_add, z, ContinuousLinearEquiv.apply_symm_apply]
  have hm : volume.real (A ∩ (z +ᵥ B)) = P.M := by
    rw [← image_vol, he]
    exact hv
  have hne : (A ∩ (z +ᵥ B)).Nonempty := by
    by_contra! h
    rw [h, measureReal_empty] at hm
    exact P.posM.ne hm
  let Z : ConvexBody (E n) := ⟨_, ha.convex.inter (hb.convex.vadd z),
    ha.isCompact.inter_right (hb.isCompact.vadd z).isClosed, hne⟩
  refine ⟨P, z, Z, ?_, ?_, hm.symm, rfl⟩
  · change volume.real (e '' A) * volume.real (e '' B) = _
    rw [image_vol, image_vol]
  · change volume.real (e '' A + e '' B) = _
    rw [← Set.image_add e, image_vol]

private theorem integ {μ : Measure (U n)} [IsFiniteMeasure μ] {f : U n → ℝ}
    (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (isClosed_tsupport f).isCompact

/-- The normalized contact data in Lemma 3.3. -/
structure Contacts (K L C : ConvexBody (E n)) (μ ν : Measure (U n)) : Prop where
  inside : (0 : E n) ∈ interior (C : Set (E n))
  unit : volume.real (C : Set (E n)) = 1
  split : area C = μ + ν
  left : ∀ᵐ u ∂μ, h C u = h K u
  right : ∀ᵐ u ∂ν, h C u = h L u
  balance : (∫ u : U n, (u : E n) ∂ν) = 0

variable {K L C : ConvexBody (E n)} {μ ν : Measure (U n)}
variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

private theorem support_integral_nonneg (Z C : ConvexBody (E n)) :
    0 ≤ ∫ u, h Z u ∂area C := by
  obtain ⟨x, hx⟩ := Z.nonempty
  have : IsFiniteMeasure (area C) := isFiniteMeasure_lpSurfaceAreaMeasure 1 C
  have hi : Integrable (fun u : U n => (u : E n)) (area C) :=
    continuous_subtype_val.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  have hzero : (∫ u : U n, ⟪x, (u : E n)⟫ ∂area C) = 0 := by
    rw [integral_inner hi, area, integral_coe_lpSurfaceAreaMeasure_one_eq_zero, inner_zero_right]
  rw [← hzero]
  exact integral_mono (integ (continuous_const.inner continuous_subtype_val))
    (integ (continuous_innerSupportFun_sphere Z)) fun u => Z.inner_le_innerSupportFun _ hx

/-- A uniform bound at every translated intersection of the perturbed pair. -/
theorem overlap_majorant (hn : 0 < n) (hc : Contacts K L C μ ν) {f : U n → ℝ}
    (hf : Continuous f) {t : ℝ} {z : E n} {Z : ConvexBody (E n)}
    (hz : (Z : Set (E n)) = perturb K f t ∩ (z +ᵥ (L : Set (E n)))) :
    volume.real (Z : Set (E n)) ≤ (1 + t * ((∫ u, f u ∂μ) / n)) ^ n := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hfirst := classical_minkowski_first_inequality_lpSurfaceAreaMeasure_one C Z hc.inside
  rw [hc.unit, one_pow, one_mul, finrank_euclideanSpace_fin] at hfirst
  have hself := inv_finrank_mul_integral_rpow_lpSurfaceAreaMeasure_self 1 C hc.inside
  simp only [Real.rpow_one, finrank_euclideanSpace_fin, hc.unit] at hself
  have hi : Integrable (fun u : U n => (u : E n)) ν :=
    continuous_subtype_val.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  have hzero : (∫ u : U n, ⟪z, (u : E n)⟫ ∂ν) = 0 := by
    rw [integral_inner hi, hc.balance, inner_zero_right]
  have hzμ : Integrable (h Z) μ := integ (continuous_innerSupportFun_sphere Z)
  have hzν : Integrable (h Z) ν := integ (continuous_innerSupportFun_sphere Z)
  have hcμ : Integrable (h C) μ := integ (continuous_innerSupportFun_sphere C)
  have hcν : Integrable (h C) ν := integ (continuous_innerSupportFun_sphere C)
  have htμ : Integrable (fun u => t * f u) μ := integ (hf.const_mul t)
  have htν : Integrable (fun u : U n => ⟪z, (u : E n)⟫) ν :=
    integ (continuous_const.inner continuous_subtype_val)
  have h₁ : (∫ u, h Z u ∂μ) ≤ (∫ u, h C u ∂μ) + t * ∫ u, f u ∂μ := by
    rw [← integral_const_mul, ← integral_add hcμ htμ]
    apply integral_mono_ae hzμ (hcμ.add htμ)
    filter_upwards [hc.left] with u hu
    change h Z u ≤ h C u + t * f u
    rw [hu]
    apply ConvexBody.innerSupportFun_le_iff.mpr
    intro x hx
    exact (mem_wulffShape_iff.mp (show x ∈ perturb K f t from
      (show x ∈ perturb K f t ∩ (z +ᵥ (L : Set (E n))) by rw [← hz]; exact hx).1)) u
  have h₂ : (∫ u, h Z u ∂ν) ≤ ∫ u, h C u ∂ν := by
    rw [← zero_add (∫ u, h C u ∂ν), ← hzero, ← integral_add htν hcν]
    apply integral_mono_ae hzν (htν.add hcν)
    filter_upwards [hc.right] with u hu
    change h Z u ≤ ⟪z, u.val⟫ + h C u
    rw [hu]
    unfold h
    rw [← ConvexBody.innerSupportFun_vadd]
    apply ConvexBody.innerSupportFun_le_iff.mpr
    intro x hx
    apply ConvexBody.inner_le_innerSupportFun
    rw [← SetLike.mem_coe, ConvexBody.coe_vadd]
    exact (show x ∈ perturb K f t ∩ (z +ᵥ (L : Set (E n))) by rw [← hz]; exact hx).2
  have hsum (X : ConvexBody (E n)) : (∫ u, h X u ∂area C) =
      (∫ u, h X u ∂μ) + ∫ u, h X u ∂ν := by
    rw [hc.split]
    exact integral_add_measure (integ (continuous_innerSupportFun_sphere X))
      (integ (continuous_innerSupportFun_sphere X))
  change (n : ℝ)⁻¹ * (∫ u, h C u ∂area C) = 1 at hself
  refine hfirst.trans (pow_le_pow_left₀
    (mul_nonneg (by positivity) (support_integral_nonneg Z C)) ?_ n)
  change (n : ℝ)⁻¹ * (∫ u, h Z u ∂area C) ≤ _
  rw [hsum] at hself ⊢
  rw [← hself, div_eq_mul_inv]
  linarith only [mul_le_mul_of_nonneg_left h₁ (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) n)),
    mul_le_mul_of_nonneg_left h₂ (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) n))]


/-- The Wulff perturbation of K supplies differentiable upper bounds for
both numerator factors at the same time, in every continuous direction. -/
theorem wulff_variation (hn : 0 < n) (hc : Contacts K L C μ ν)
    (hk : (0 : E n) ∈ interior (K : Set (E n)))
    (hl : (0 : E n) ∈ interior (L : Set (E n))) {f : U n → ℝ} (hf : Continuous f) :
    Perturbation n (volume.real (K : Set (E n))) (volume.real (L : Set (E n)))
      (volume.real (↑(K + L) : Set (E n))) (∫ u, f u ∂area K)
      (∫ u, f u ∂area (K + L)) (∫ u, f u ∂μ) := by
  have hs : (0 : E n) ∈ interior (↑(K + L) : Set (E n)) := by
    rw [ConvexBody.coe_add]
    exact (interior_maximal (add_subset_add interior_subset interior_subset)
      isOpen_interior.add_right) ⟨0, hk, 0, hl, zero_add _⟩
  let v := (∫ u, f u ∂μ) / n
  refine ⟨fun t => volume.real (perturb K f t), fun t => volume.real (perturb (K+L) f t),
    fun t => (1 + t * v) ^ n, ?_, ?_, by simp, hasDerivAt_volumeReal_wulffShape K hk hf,
    hasDerivAt_volumeReal_wulffShape (K + L) hs hf, ?_, ?_⟩
  · simp [perturb, h, wulffShape_innerSupportFun_eq]
  · simp only [zero_mul, add_zero, perturb, h, wulffShape_innerSupportFun_eq]
  · have hd := (((hasDerivAt_id' (0 : ℝ)).mul_const v).const_add 1).pow n
    simpa [Pi.pow_def, v, mul_div_cancel₀ _ (show (n : ℝ) ≠ 0 by positivity)] using hd
  · filter_upwards [eventually_isOriginConvexBody_wulffPerturb
      ((isOriginConvexBody_toConvexBody_iff K).mpr hk) hf] with t ht
    have ht' : IsOriginConvexBody (perturb K f t) := by
      simpa only [wulffPerturb_def, supportFun_eq_innerSupportFun, perturb, h] using ht
    obtain ⟨P, z, Z, hV, hS, hM, hZ⟩ := candidate ht'
      ((isOriginConvexBody_toConvexBody_iff L).mpr hl)
    refine ⟨P, hV, hS.trans_le ?_, hM.trans_le (overlap_majorant hn hc hf hZ)⟩
    have hcpt : IsCompact (perturb (K+L) f t) :=
      isCompact_wulffShape ((continuous_innerSupportFun_sphere (K+L)).add (hf.const_mul _))
    apply measureReal_mono _ hcpt.measure_lt_top.ne
    rintro _ ⟨x, hx, y, hy, rfl⟩
    apply mem_wulffShape_iff.mpr
    intro u
    have hx' : ⟪x, u.val⟫ ≤ K.innerSupportFun u.val + t * f u :=
      (mem_wulffShape_iff.mp hx) u
    change ⟪x + y, u.val⟫ ≤ (K + L).innerSupportFun u.val + t * f u
    rw [inner_add_left, ConvexBody.innerSupportFun_add]
    linarith only [hx', L.inner_le_innerSupportFun u.val hy]

end Dar.Competitor
