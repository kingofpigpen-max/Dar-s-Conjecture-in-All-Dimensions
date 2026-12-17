module

public import Dar.MeanWidth
public import Dar.Minimum
public import Dar.Stationarity
import TauCeti.Analysis.Convex.Measure

@[expose] public section

/-!
# Uniform frames for minimizing pairs

A minimizing pair of unit maximum overlap has bounded sum volume.
Round its sum by a maximal determinant frame, then rescale the frame
to preserve volume. A second compactness argument bounds the operators
after this change of coordinates.
-/

open MeasureTheory Set Metric Filter Topology ConvexBody
open scoped Pointwise RealInnerProductSpace

namespace Dar.WidthFrame
open Competitor

variable {n r : ℕ} {P : Bodies n} {K L C : ConvexBody (E n)}
    {w : ℝ} {G : Geometry}

noncomputable def coord (n : ℕ) : E n ≃L[ℝ] Space n :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)

theorem coord_volume (S : Set (E n)) : volume.real (coord n '' S) = volume.real S := by
  have hp : MeasurePreserving (coord n) volume volume := PiLp.volume_preserving_ofLp (Fin n)
  have he := hp.measure_preimage_emb (coord n).toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (coord n '' S)
  rw [Set.preimage_image_eq _ (coord n).injective] at he
  exact congrArg ENNReal.toReal he.symm

theorem coord_symm_image (S : Set (Space n)) : coord n '' ((coord n).symm '' S) = S := by
  rw [image_image]
  simp

theorem coord_interior {S : Set (E n)} (hi : (interior S).Nonempty) :
    (interior (coord n '' S)).Nonempty := by
  change (interior ((coord n).toHomeomorph '' S)).Nonempty
  rw [← (coord n).toHomeomorph.image_interior]
  exact hi.image _

private theorem sum_bound (G : Geometry) (hw : 1/2 < w) (hw' : w < 1) (hn : 1 ≤ n) :
    ∃ b : ℝ, 0 < b ∧ ∀ P : Bodies n, (G.data w).Minimizer w n P → P.volumes.sumVol ≤ b := by
  let c := (w ^ w * (1 - w) ^ (1 - w)) ^ n
  have hc : 0 < c := (G.best_bounds hw hw' hn).1
  refine ⟨(1/c) ^ (1-w)⁻¹, Real.rpow_pos_of_pos (one_div_pos.mpr hc) _, fun P hp => ?_⟩
  apply (Real.le_rpow_inv_iff_of_pos P.volumes.sum_pos.le (one_div_pos.mpr hc).le
    (sub_pos.mpr hw')).mpr
  rw [le_div_iff₀ hc, mul_comm]
  have hq : P.volumes.quotient w n ≤ 1 := hp.attained.ge.trans (G.best_bounds hw hw' hn).2.2
  have h := (P.quotient_lower hw hw').trans hq
  rw [show P.M = 1 from hp.normalized, div_one] at h
  exact h

/-- Round in product coordinates, keeping the full absolute Jacobian
equal to one. The containing set is fixed before the choice of the pair. -/
theorem frames (G : Geometry) (hw : 1/2 < w) (hw' : w < 1) (hn : 1 ≤ n) :
    ∃ D : Set (E n), IsCompact D ∧ ∀ {P : Bodies n} {K L C : ConvexBody (E n)},
      (G.data w).Minimizer w n P → Position P K L C →
      ∃ e : E n ≃L[ℝ] E n, (∀ S : Set (E n), volume.real (e '' S) = volume.real S) ∧
        e '' (↑(K + L) : Set (E n)) ⊆ D := by
  have hn0 : n ≠ 0 := by omega
  obtain ⟨δ,hδ,hr⟩ := exists_round_image hn
  obtain ⟨b,hb,hs⟩ := sum_bound G hw hw' hn
  let R := max 1 (b / δ)
  have hR : 1 ≤ R := le_max_left _ _
  refine ⟨(coord n).symm '' Metric.closedBall (0 : Space n) R,
    (isCompact_closedBall 0 R).image (coord n).symm.continuous, ?_⟩
  intro P K L C hp h
  let S := coord n '' (↑(K + L) : Set (E n))
  have hi := h.inside
  rw [h.inter, interior_inter] at hi
  have hk : (K : Set (E n)) ⊆ ↑(K + L) := by
    rw [coe_add]
    exact fun x hx => ⟨x,hx,0,interior_subset hi.2,add_zero x⟩
  have h₀ : (0 : Space n) ∈ S := ⟨0, hk (interior_subset hi.1), map_zero _⟩
  have hiS : (interior S).Nonempty := coord_interior ⟨0,interior_mono hk hi.1⟩
  obtain ⟨f,hf,hf'⟩ := hr S ((K+L).isCompact.image (coord n).continuous)
    ((K+L).convex.linear_image (coord n).toLinearEquiv.toLinearMap) hiS h₀
  let d := |LinearMap.det (f : Space n →ₗ[ℝ] Space n)|
  have hfvol (X : Set (Space n)) : volume.real (f '' X) = d * volume.real X := by
    rw [Measure.real, Measure.addHaar_image_continuousLinearEquiv, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _)]
    rfl
  have hv : volume.real S = P.volumes.sumVol := (coord_volume _).trans h.sum
  rw [hfvol, hv] at hf
  have hd := pos_of_mul_pos_left (hδ.trans_le hf) P.volumes.sum_pos.le
  let t := d⁻¹ ^ (n : ℝ)⁻¹
  have ht : 0 < t := Real.rpow_pos_of_pos (inv_pos.mpr hd) _
  have ht' : t ^ n = d⁻¹ := Real.rpow_inv_natCast_pow (inv_pos.mpr hd).le hn0
  have htR : t ≤ R := by
    apply le_of_pow_le_pow_left₀ hn0 (zero_le_one.trans hR)
    rw [ht']
    refine le_trans ?_ (le_self_pow₀ hR hn0)
    refine le_trans ?_ (le_max_right _ _)
    rw [inv_le_iff_one_le_mul₀ hd, mul_comm, ← mul_div_assoc, one_le_div hδ]
    exact hf.trans (mul_le_mul_of_nonneg_left (hs P hp) hd.le)
  let g := (LinearEquiv.smulOfNeZero ℝ (Space n) t ht.ne').toContinuousLinearEquiv
  let e := (((coord n).trans f).trans g).trans (coord n).symm
  have he (X : Set (E n)) : e '' X = (coord n).symm '' (t • (f '' (coord n '' X))) := by
    change e '' X = (coord n).symm '' (g '' (f '' (coord n '' X)))
    simp only [image_image]
    rfl
  refine ⟨e, ?_, ?_⟩
  · intro X
    rw [he, ← coord_volume, coord_symm_image, volume_real_dilate _ ht.le, ht', hfvol,
      inv_mul_cancel_left₀ hd.ne', coord_volume]
  · rw [he]
    apply image_mono
    rintro _ ⟨_, ⟨x,hx,rfl⟩,rfl⟩
    change t • f x ∈ Metric.closedBall (0 : Space n) R
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.le]
    exact (mul_le_of_le_one_right ht.le (hf' x hx)).trans htR


/-- Pulling a linear image through the inverse frame leaves its width unchanged. -/
theorem W_pull (e : E n ≃L[ℝ] E n) (T : E n →L[ℝ] E r) (K : ConvexBody (E n)) :
    W (T.comp e.symm.toContinuousLinearMap) (K.map e.toContinuousLinearMap) = W T K := by
  have he : (K.map e.toContinuousLinearMap).map (T.comp e.symm.toContinuousLinearMap) =
      K.map T := by
    apply ConvexBody.ext
    rw [coe_map, coe_map, coe_map, image_image]
    simp
  simp only [W, imageWidth, he]

/-- Near a full-dimensional limit the lower bound for the width on the
operator unit sphere stays positive uniformly in the operator. -/
theorem operator_subseq {A : ℕ → ConvexBody (E n)} (hA : Tendsto A atTop (𝓝 C))
    (hi : (interior (C : Set (E n))).Nonempty) {b : ℝ} (T : ℕ → E n →L[ℝ] E r)
    (hb : ∀ i, W (T i) (A i) ≤ b) :
    ∃ (U : E n →L[ℝ] E r) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (T ∘ φ) atTop (𝓝 U) := by
  obtain ⟨c,hc,hc'⟩ := W_coercive_body r C hi
  have hne : ∀ᶠ B in 𝓝 C, ∀ S ∈ sphere (0 : E n →L[ℝ] E r) 1, c/2 < W S B := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro S hS
    have hs := hc' S
    rw [mem_sphere_zero_iff_norm.mp hS, mul_one] at hs
    have hf : Continuous (fun z : ConvexBody (E n) × (E n →L[ℝ] E r) => W z.2 z.1) :=
      (continuous_W n r).comp (continuous_snd.prodMk continuous_fst)
    exact hf.continuousAt.eventually (lt_mem_nhds ((half_lt_self hc).trans_le hs))
  have hc₂ := half_pos hc
  have hnorm : ∀ᶠ i in atTop, T i ∈ Metric.closedBall 0 (b / (c / 2)) := by
    filter_upwards [hA.eventually hne] with i h
    rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀ hc₂]
    refine le_trans ?_ (hb i)
    by_cases ht : T i = 0
    · simpa [ht] using W_nonneg (T i) (A i)
    have hs : ‖T i‖⁻¹ • T i ∈ sphere (0 : E n →L[ℝ] E r) 1 := by
      apply mem_sphere_zero_iff_norm.mpr
      rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr ht)]
    have hl := h _ hs
    rw [W_smul_of_nonneg _ _ (by positivity : 0 ≤ ‖T i‖⁻¹),
      lt_inv_mul_iff₀ (norm_pos_iff.mpr ht)] at hl
    exact hl.le
  obtain ⟨U,_,φ,hφ,ht⟩ := (isCompact_closedBall _ _).tendsto_subseq' hnorm.frequently
  exact ⟨U,φ,hφ,ht⟩

/-- A common subsequence for three convex bodies inside one compact set. -/
theorem triple_subseq {D : Set (E n)} (hd : IsCompact D)
    (A B F : ℕ → ConvexBody (E n))
    (ha : ∀ i, (A i : Set (E n)) ⊆ D) (hb : ∀ i, (B i : Set (E n)) ⊆ D)
    (hf : ∀ i, (F i : Set (E n)) ⊆ D) :
    ∃ (K L C : ConvexBody (E n)) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (A ∘ φ) atTop (𝓝 K) ∧ Tendsto (B ∘ φ) atTop (𝓝 L) ∧
      Tendsto (F ∘ φ) atTop (𝓝 C) := by
  have h := ConvexBody.isCompact_setOf_subset hd
  obtain ⟨⟨K,L,C⟩,_,φ,hφ,ht⟩ := (h.prod (h.prod h)).tendsto_subseq
    (x := fun i => (A i,B i,F i)) (fun i => ⟨ha i,hb i,hf i⟩)
  simp only [nhds_prod_eq] at ht
  exact ⟨K,L,C,φ,hφ,ht.fst,ht.snd.fst,ht.snd.snd⟩

theorem translate_tendsto {A : ℕ → ConvexBody (E n)} (hA : Tendsto A atTop (𝓝 C))
    (x : E n) : Tendsto (fun i => x +ᵥ A i) atTop (𝓝 (x +ᵥ C)) := by
  have he (X : ConvexBody (E n)) : x +ᵥ X = ConvexBody.singleton x + X := by
    apply ConvexBody.ext
    rw [coe_vadd, coe_add, coe_singleton, singleton_add]
    rfl
  simp_rw [he]
  exact tendsto_const_nhds.add hA

end Dar.WidthFrame
