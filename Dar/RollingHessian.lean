module

public import Dar.Rolling
public import Dar.RollingDet

@[expose] public section

/-!
# From Monge–Ampère comparison to a lower bound for second differences

First pass to the absolutely continuous parts of the two measures.
At a point with both Alexandrov expansions, the second differences
recover the quadratic forms of the Hessians in every direction. The
determinant estimate gives a uniform lower bound for the first form.
-/

open MeasureTheory Measure Set Filter Topology Convex TauCeti Asymptotics
open scoped RealInnerProductSpace ENNReal

namespace Dar.Rolling
open Competitor

/-- To compare densities it suffices to delete a null set carrying
the singular part of the larger measure. -/
private theorem monotone_density {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    (ρ : Measure α) [SigmaFinite ρ] [SigmaFinite ν] (h : μ ≤ ν) :
    μ.rnDeriv ρ ≤ᵐ[ρ] ν.rnDeriv ρ := by
  let hs := mutuallySingular_singularPart ν ρ
  let S := hs.nullSet
  have hm : ∀ᵐ x ∂ρ.withDensity (μ.rnDeriv ρ), x ∈ S := by
    rw [ae_iff]
    exact withDensity_absolutelyContinuous ρ _ hs.measure_compl_nullSet
  have hd : ρ.withDensity (μ.rnDeriv ρ) ≤ ρ.withDensity (ν.rnDeriv ρ) := by
    calc
      _ = (ρ.withDensity (μ.rnDeriv ρ)).restrict S := (restrict_eq_self_of_ae_mem hm).symm
      _ ≤ ν.restrict S := restrict_mono Subset.rfl ((withDensity_rnDeriv_le _ _).trans h)
      _ ≤ _ := by
        conv_lhs => rw [← singularPart_add_rnDeriv ν ρ]
        rw [restrict_add,restrict_eq_zero.mpr hs.measure_nullSet,zero_add]
        exact restrict_le_self
  apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (measurable_rnDeriv μ ρ)
  intro s hs _
  simpa only [withDensity_apply _ hs] using hd s

variable {n : ℕ} {f g : E n → ℝ}

theorem coe_epigraph (hf : ConvexOn ℝ univ f) :
    Convex ℝ {p : E n × ℝ | (f p.1 : EReal) ≤ (p.2 : EReal)} := by
  simpa using hf.convex_epigraph

theorem hessian_det_ae (hf : ConvexOn ℝ univ f) (hg : ConvexOn ℝ univ g)
    {d : ℝ} (hd : 0 < d)
    (hm : ENNReal.ofReal d • mongeAmpereMeasure volume (fun x => (g x : EReal)) ≤
      mongeAmpereMeasure volume (fun x => (f x : EReal))) :
    ∀ᵐ x ∂volume, ∃ A B : E n →L[ℝ] E n,
      HasAlexandrovHessian (fun x => (f x : EReal)) x A ∧
      HasAlexandrovHessian (fun x => (g x : EReal)) x B ∧ d * B.det ≤ A.det := by
  let F (x) := (f x : EReal)
  let G (x) := (g x : EReal)
  have hf' : Convex ℝ {p : E n × ℝ | F p.1 ≤ p.2} := coe_epigraph hf
  have hg' : Convex ℝ {p : E n × ℝ | G p.1 ≤ p.2} := coe_epigraph hg
  have hf₀ (x) : F x ≠ ⊥ := EReal.coe_ne_bot _
  have hg₀ (x) : G x ≠ ⊥ := EReal.coe_ne_bot _
  have := sigmaFinite_mongeAmpereMeasure volume F
  have := sigmaFinite_mongeAmpereMeasure volume G
  filter_upwards [ae_hasAlexandrovHessian volume hf' hf₀,ae_hasAlexandrovHessian volume hg' hg₀,
    rnDeriv_mongeAmpereMeasure_ae_eq_alexandrovHessianDet volume hf' hf₀,
    rnDeriv_mongeAmpereMeasure_ae_eq_alexandrovHessianDet volume hg' hg₀,
    rnDeriv_smul_left_of_ne_top' (mongeAmpereMeasure volume G) volume
      (ENNReal.ofReal_ne_top (r := d)), monotone_density volume hm] with x hA hB h₁ h₂ hs hle
  have ha := hA (EReal.coe_ne_top _)
  have hb := hB (EReal.coe_ne_top _)
  refine ⟨_,_,ha,hb,?_⟩
  rw [← ha.alexandrovHessianDet_eq hf' hf₀,← hb.alexandrovHessianDet_eq hg' hg₀,
    ← ENNReal.ofReal_le_ofReal_iff (alexandrovHessianDet_nonneg F x),ENNReal.ofReal_mul hd.le]
  rw [hs,h₁,Pi.smul_apply,h₂,smul_eq_mul] at hle
  exact hle

private theorem along_line (x y : E n) :
    Tendsto (fun t : ℝ => x + t • y) (𝓝[>] 0) (𝓝 x) :=
  ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' 0 x
    (by simp)).mono_left nhdsWithin_le_nhds

/-- Central differences remove the linear term in the Alexandrov expansion. -/
theorem second_difference (hf : ConvexOn ℝ univ f) {x : E n} {A : E n →L[ℝ] E n}
    (hA : HasAlexandrovHessian (fun x => (f x : EReal)) x A) (y : E n) :
    Tendsto (fun t : ℝ => (f (x+t•y) + f (x-t•y) - 2*f x) / t^2)
      (𝓝[>] 0) (𝓝 ⟪A y,y⟫) := by
  have hn := eventually_nonempty_subdifferential (x := x) (coe_epigraph hf)
    (fun _ => EReal.coe_ne_bot _) (Eventually.of_forall fun _ => EReal.coe_ne_top _)
  have he := isLittleO_of_forall_mem_subdifferential_norm_sub_le hn (hasAlexandrovHessian_iff.mp hA).2.2
  have ht (z : E n) :
      (fun t : ℝ => ‖x + t • z - x‖ ^ 2) =O[𝓝[>] 0] (fun t : ℝ => t^2) := by
    refine ((isBigO_refl (fun t : ℝ => t^2) (𝓝[>] 0)).const_mul_left (‖z‖^2)).congr_left ?_
    intro t
    rw [add_sub_cancel_left,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,mul_comm]
  have hres (z : E n) :=
    ((he.comp_tendsto (along_line x z)).trans_isBigO (ht z)).tendsto_div_nhds_zero
  have hlim := ((hres y).add (hres (-y))).add_const ⟪A y,y⟫
  rw [zero_add,zero_add] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t ≠ 0 := (mem_Ioi.mp ht).ne'
  simp only [Function.comp_apply,EReal.toReal_coe,add_sub_cancel_left,smul_neg,
    map_neg,map_smul,inner_neg_left,inner_neg_right,real_inner_smul_left,real_inner_smul_right]
  rw [sub_eq_add_neg x (t • y)]
  field_simp
  ring

/-- An almost-everywhere Hessian lower bound in the form of a strict
inequality on small positive increments along each nonzero direction. -/
theorem ae_diff_lower (hn : 0 < n) {f g : E n → ℝ}
    (hf : ConvexOn ℝ univ f) (hg : ConvexOn ℝ univ g)
    (_hf' : Continuous f) (_hg' : Continuous g)
    {d a b : ℝ} (hd : 0 < d) (ha : 0 < a) (hb : 0 < b)
    (hmeas : ENNReal.ofReal d • mongeAmpereMeasure volume (fun x => (g x : EReal)) ≤
      mongeAmpereMeasure volume (fun x => (f x : EReal)))
    (hcomp : ∀ x : E n, x ≠ 0 → ∀ᶠ y : E n in 𝓝 0,
      a * (f (x+y) + f (x-y) - 2*f x) ≤ g (x+y) + g (x-y) - 2*g x ∧
      b * ‖y‖^2 ≤ g (x+y) + g (x-y) - 2*g x) :
    ∃ c : ℝ, 0 < c ∧ ∀ᵐ x ∂volume, ∀ y : E n, y ≠ 0 → ∀ᶠ t in 𝓝[>] (0 : ℝ),
      c * ‖y‖^2 * t^2 < f (x+t•y) + f (x-t•y) - 2*f x := by
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hzero : ∀ᵐ x : E n ∂volume, x ≠ 0 := by simp [ae_iff]
  refine ⟨(d * a^(n-1) * b)/2,by positivity,?_⟩
  filter_upwards [hzero,hessian_det_ae hf hg hd hmeas] with x hx h
  obtain ⟨A,B,hA,hB,hdet⟩ := h
  have hline (y : E n) : Tendsto (fun t : ℝ => t • y) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_add] using along_line 0 y
  have hu (y : E n) : a * ⟪A y,y⟫ ≤ ⟪B y,y⟫ := by
    apply le_of_tendsto_of_tendsto ((second_difference hf hA y).const_mul a)
      (second_difference hg hB y)
    filter_upwards [(hline y).eventually (hcomp x hx)] with t ht
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right ht.1 (sq_nonneg _)
  have hl (y : E n) : b * ‖y‖^2 ≤ ⟪B y,y⟫ := by
    apply ge_of_tendsto (second_difference hg hB y)
    filter_upwards [(hline y).eventually (hcomp x hx),self_mem_nhdsWithin] with t ht ht'
    rw [le_div_iff₀ (sq_pos_of_pos (mem_Ioi.mp ht'))]
    have hh := ht.2
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at hh
    exact le_trans (le_of_eq (by ring)) hh
  intro y hy
  have hlow := det_compare hn (hasAlexandrovHessian_iff.mp hA).2.1
    (hasAlexandrovHessian_iff.mp hB).2.1 hd ha hb hu hl hdet y
  have hh := (mul_lt_mul_of_pos_right (half_lt_self (by positivity : 0 < d * a^(n-1) * b))
    (sq_pos_of_pos (norm_pos_iff.mpr hy))).trans_le hlow
  filter_upwards [(second_difference hf hA y).eventually (lt_mem_nhds hh),self_mem_nhdsWithin]
    with t ht ht'
  exact (lt_div_iff₀ (sq_pos_of_pos (mem_Ioi.mp ht'))).mp ht

end Dar.Rolling
