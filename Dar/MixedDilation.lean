module

public import Dar.MixedScaling

@[expose] public section

/-!
# Dilation in complementary coordinate subspaces

An overall positive factor normalizes the determinant while keeping
the prescribed ratio of the two directional dilation factors.
-/

open MeasureTheory Set Filter Topology TauCeti SchwartzMap
open scoped ENNReal NNReal SchwartzMap

namespace Dar.MixedDerivative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ι J : Type*} [Fintype J] {L : Filter ι}

theorem diagonal (B : OrthonormalBasis J ℝ E) (d : J → ℝ) (hd : ∏ j, d j = 1) :
    ∃ D : E ≃L[ℝ] E, MeasurePreserving D volume volume ∧ ∀ j, D (B j) = d j • B j := by
  classical
  let f := B.toBasis.constr ℝ (fun j => d j • B j)
  have he (j : J) : f (B j) = d j • B j := B.toBasis.constr_basis ℝ _ j
  have hf : LinearMap.det f = 1 := by
    have hm : LinearMap.toMatrix B.toBasis B.toBasis f = Matrix.diagonal d := by
      ext i j
      rw [LinearMap.toMatrix_apply,OrthonormalBasis.coe_toBasis,he,map_smul]
      by_cases h : i = j
      · subst i
        simp
      · simp [h]
    rw [← LinearMap.det_toMatrix B.toBasis,hm,Matrix.det_diagonal,hd]
  have hunit : IsUnit (LinearMap.det f) := hf.symm ▸ isUnit_one
  let D := (LinearMap.equivOfIsUnitDet hunit).toContinuousLinearEquiv
  have hD : (D : E → E) = ⇑f := funext (LinearMap.equivOfIsUnitDet_apply hunit)
  refine ⟨D,⟨D.continuous.measurable,?_⟩,fun j => (congrFun hD _).trans (he j)⟩
  rw [hD,Measure.map_linearMap_addHaar_eq_smul_addHaar _
    (show LinearMap.det f ≠ 0 by rw [hf]; exact one_ne_zero),hf]
  simp

theorem dilation [Nonempty J] (B : OrthonormalBasis J ℝ E) (S : Set J) {t : ℝ} (ht : 0 < t) :
    ∃ a b : ℝ, ∃ D : E ≃L[ℝ] E, 0 < a ∧ 0 < b ∧ a/b = t ∧
      MeasurePreserving D volume volume ∧ (∀ j ∈ S, D (B j) = a • B j) ∧
        ∀ j ∉ S, D (B j) = b • B j := by
  classical
  let d (j : J) := if j ∈ S then t else 1
  have hp : 0 < ∏ j, d j := Finset.prod_pos fun j _ => by unfold d; split <;> positivity
  let b := (∏ j, d j)⁻¹ ^ ((Fintype.card J : ℝ)⁻¹)
  have hb : 0 < b := Real.rpow_pos_of_pos (inv_pos.mpr hp) _
  have hd : ∏ j, (d j * b) = 1 := by
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ]
    unfold b
    rw [Real.rpow_inv_natCast_pow (inv_pos.mpr hp).le Fintype.card_ne_zero,mul_inv_cancel₀ hp.ne']
  obtain ⟨D,hD,he⟩ := diagonal B _ hd
  refine ⟨t*b,b,D,mul_pos ht hb,hb,mul_div_cancel_right₀ _ hb.ne',hD,?_,?_⟩
  · intro j hj
    simpa only [d,ite_eq_left hj] using he j
  · intro j hj
    simpa only [d,ite_eq_right hj,one_mul] using he j

theorem balanced [Nontrivial E] (B : OrthonormalBasis J ℝ E) (S : Set J)
    {v w : J} (hv : v ∈ S) (hw : w ∉ S)
    (u : ι → 𝓢(E, ℂ)) {M : ℝ} (hu : ∀ i, ‖entry (B v) (B w) (u i)‖ ≤ M)
    {t : ι → ℝ} (ht : ∀ i, 0 < t i)
    (h₁ : ∀ j ∈ S, Tendsto (fun i => ENNReal.ofReal (t i) *
      ∫⁻ x, ‖entry (B j) (B v) (u i) x‖ₑ) L (𝓝 0))
    (h₂ : ∀ j ∉ S, Tendsto (fun i => ENNReal.ofReal (t i)⁻¹ *
      ∫⁻ x, ‖entry (B j) (B w) (u i) x‖ₑ) L (𝓝 0)) :
    Tendsto (fun i => eLpNorm (entry (B v) (B w) (u i)) (3/2) volume) L (𝓝 0) := by
  let : Nonempty J := ⟨v⟩
  choose a b D ha hb he hD hd hf using fun i => dilation B S (ht i)
  apply scaled_blocks B (B v) (B w) u hu ha hb hD (fun i => hd i v hv) (fun i => hf i w hw)
  intro j
  by_cases hj : j ∈ S
  · refine Or.inl ⟨fun i => hd i j hj,?_⟩
    simp_rw [he]
    exact h₁ j hj
  · refine Or.inr ⟨fun i => hf i j hj,?_⟩
    have hi (i) : b i / a i = (t i)⁻¹ := by rw [← he,inv_div]
    simp_rw [hi]
    exact h₂ j hj

end Dar.MixedDerivative
