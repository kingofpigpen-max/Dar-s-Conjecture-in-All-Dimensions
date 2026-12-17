module

public import Dar.HodgeTransform
public import Dar.TransverseRadius

@[expose] public section

/-!
# The scalar factor on transverse sections

The top coefficient of the area polynomial in a ball perturbation
is the density divided by the determinant of the transverse radius.
Taking the limit of the rescaled polynomials preserves log-concavity.
When the radius is affine the quotient is smooth in the interior.
-/

open Module Set Filter Topology
open scoped RealInnerProductSpace

namespace Dar.Transverse
open Prekopa

variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {O : Set X} {A : X → Operator F} {x z : X} {f : X → ℝ}

theorem det_smooth :
    ContDiff ℝ 2 (fun B : Operator F => LinearMap.det B.toLinearMap) := by
  let n := finrank ℝ F
  let e := Hodge.orientation F
  let v := e.symm 1
  have he (B : Operator F) : LinearMap.det B.toLinearMap = e (wedge n B v) := by
    have h := Hodge.top_det rfl e.toLinearMap B.toLinearMap v
    rw [LinearEquiv.coe_coe,show e v = 1 from e.apply_symm_apply 1,mul_one] at h
    exact h.symm
  rw [funext he]
  exact e.toContinuousLinearEquiv.contDiff.comp
    ((wedge_smooth n).clm_apply contDiff_const)

theorem quotient_smooth {R : X →ᴬ[ℝ] Operator F}
    (hp : ∀ z ∈ O, (R z).IsPositive) (hd : ∀ z ∈ O, Definite (R z))
    (hf : ContDiffOn ℝ 2 f O) :
    ContDiffOn ℝ 2 (fun z => f z / LinearMap.det (R z).toLinearMap) O :=
  hf.div (det_smooth.comp R.contDiff).contDiffOn (fun z hz => (det_pos (hp z hz) (hd z hz)).ne')

private theorem det_limit (B : Operator F) :
    Tendsto (fun t : ℝ => LinearMap.det (1+t • B.toLinearMap)) (𝓝[>] 0) (𝓝 1) := by
  have hc := (det_smooth (F := F)).continuous.comp
    (show Continuous (fun t : ℝ => (1 : Operator F)+t • B) from by fun_prop)
  have he := hc.continuousWithinAt (x := 0) (s := Ioi (0:ℝ))
  simp only [ContinuousWithinAt,Function.comp_def,zero_smul,add_zero] at he
  change Tendsto _ _ (𝓝 (LinearMap.det (1 : F →ₗ[ℝ] F))) at he
  rw [map_one] at he
  exact he

namespace Joint

theorem leading (h : Joint O A) (hx : x ∈ O) (hz : z ∈ O) :
    let W := LinearMap.range (A x).toLinearMap
    Tendsto (fun t : ℝ => t^finrank ℝ W * LinearMap.det (1+t⁻¹ • (A z).toLinearMap))
      (𝓝[>] 0) (𝓝 ((LinearMap.det (radius W A z).toLinearMap)⁻¹)) := by
  let W := LinearMap.range (A x).toLinearMap
  let R := radius W A z
  have hp := det_pos (h.radius_positive hx hz) (h.radius_definite hx hz)
  have he : 0 < LinearMap.det R.toLinearMap := hp
  have ht := (det_limit R).div_const (LinearMap.det R.toLinearMap)
  rw [one_div] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  rw [div_eq_iff he.ne',mul_assoc,h.radius_det hx hz,← LinearMap.det_smul,
    smul_add,smul_inv_smul₀ ht'.ne',add_comm]

theorem leading_log (h : Joint O A) (hx : x ∈ O) (hf : ∀ z ∈ O, 0 < f z)
    (hl : ∀ t : ℝ, 0 ≤ t → ConcaveOn ℝ O
      (fun z => Real.log (f z * LinearMap.det (1 + t • (A z).toLinearMap)))) :
    let W := LinearMap.range (A x).toLinearMap
    ConcaveOn ℝ O (fun z => Real.log (f z / LinearMap.det (radius W A z).toLinearMap)) := by
  let W := LinearMap.range (A x).toLinearMap
  let P := fun (t : ℝ) z => f z * LinearMap.det (1 + t • (A z).toLinearMap)
  let q := fun z => f z / LinearMap.det (radius W A z).toLinearMap
  have hp (z) (hz : z ∈ O) : 0 < q z :=
    div_pos (hf _ hz) (det_pos (h.radius_positive hx hz) (h.radius_definite hx hz))
  have hc (z) (hz : z ∈ O) :
      Tendsto (fun t : ℝ => Real.log (t^finrank ℝ W) + Real.log (P t⁻¹ z))
        (𝓝[>] 0) (𝓝 (Real.log (q z))) := by
    have ht := (h.leading hx hz).const_mul (f z)
    rw [← div_eq_mul_inv] at ht
    apply (ht.log (hp z hz).ne').congr'
    filter_upwards [self_mem_nhdsWithin] with t h₀
    have h₁ : 0 < t := h₀
    have h₂ : 0 < P t⁻¹ z := mul_pos (hf _ hz)
      (Wedge.positive_det (h.positive _ hz).toLinearMap (inv_nonneg.mpr h₁.le))
    rw [← Real.log_mul (pow_pos h₁ _).ne' h₂.ne',mul_left_comm]
  refine ⟨h.convex,?_⟩
  intro a ha b hb s t hs ht he
  have hz := h.convex ha hb hs ht he
  simp only [smul_eq_mul]
  apply le_of_tendsto_of_tendsto (((hc a ha).const_mul s).add ((hc b hb).const_mul t))
    (hc _ hz)
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hh := (hl u⁻¹ (inv_nonneg.mpr (le_of_lt hu))).2 ha hb hs ht he
  simp only [smul_eq_mul] at hh
  unfold P
  linarith only [hh,congrArg (fun v => v * Real.log (u ^ finrank ℝ W)) he]

end Joint

end Dar.Transverse
