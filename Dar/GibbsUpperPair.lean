module

public import Dar.GibbsShellLimit
public import Dar.ActionMinimum

@[expose] public section

/-!
# The mixed estimate for the original pullback

The test form is first projected to the tangent plane. The shape
operator kills the normal, so this leaves its quadratic energy
unchanged. The pointwise boundary hypothesis now applies directly.
-/

open Set MeasureTheory Filter Module TauCeti exteriorPower ConvexBody Topology TopologicalSpace
open scoped RealInnerProductSpace Pointwise Manifold

namespace Dar.Gibbs
open Competitor Boundary Boundary.Smoothing Vanishing

noncomputable section

variable {n k : ℕ} [NeZero n] {K Y : ConvexBody (E n)} {s : ℝ}
  {A D : Opens (U n)} {J : Set (U n)} {v : E n → E n}
  {α : E n → Form n k} {g' : E n → ℝ} {x : E n} {e : U n → Blade n k}
  {f q : U n → ℝ}
  (N : Neighborhood K v A D J) (hn : 2 ≤ n)
  (hi : (0:E n) ∈ interior (K : Set (E n))) (hs : 0 < s) (he : K = Y+s • unitBall n)
  (hx : x ∈ frontier (K : Set (E n))) (hd : DifferentiableAt ℝ (gauss Y) x)

include hi hs he hx hd in
theorem curvature_angular (w : Blade n k) :
    let v := exteriorPower.map k (angular (normal K x)).toLinearMap w
    ⟪curvature Y k x v,v⟫ = ⟪curvature Y k x w,w⟫ := by
  have h₀ := (shape_on_tangent hi hs he hx hd).2.1
  have hc : (shape Y x).toLinearMap.comp (angular (normal K x)).toLinearMap =
      (shape Y x).toLinearMap := by
    ext b : 1
    change shape Y x (angular (normal K x) b) = shape Y x b
    rw [angular_apply,map_sub,map_smul,h₀,smul_zero,sub_zero]
  intro v
  have hv : curvature Y k x v = curvature Y k x w := by
    change exteriorPower.map k (shape Y x).toLinearMap
      (exteriorPower.map k (angular (normal K x)).toLinearMap w) = _
    rw [← LinearMap.comp_apply,← exteriorPower.map_comp,hc]
    rfl
  rw [hv,curvature_symm hi hs he hx hd,hv,real_inner_comm]

/-- The radial integral in the original variable. -/
def boundaryValue (K : ConvexBody (E n)) (α : E n → Form n k)
    (e : U n → Blade n k) (x : E n) :=
  ∫ t in Icc (1:ℝ) 2, ⟪(normal K x).val,x⟫^(n+1)*t^(n-1)*
    shellPair K e (raw α) (ψ K x t)

variable [Fact (finrank ℝ (E n) = n-1+1)] (a : A) (η : closedForms (𝓡 (n-1)) A k)
  (heq : EqOn α (weakPull N.Γ (pull a η)) N.W)

include hi hs he hx hd heq in
theorem boundaryValue_eq (hj : normal K x ∈ J)
    (hdv : DifferentiableAt ℝ v x) {u : U n} (hu : u ∈ A) (hv : u.val = v x) :
    boundaryValue K α e x = ⟪normalVector η u, exteriorPower.map k (fderiv ℝ v x).toLinearMap
      (exteriorPower.map k (angular (normal K x)).toLinearMap (e (normal K x)))⟫ := by
  refine Eq.trans (b:=∫ _ : ℝ in Icc 1 2, ⟪normalVector η u,
    exteriorPower.map k (fderiv ℝ v x).toLinearMap
      (exteriorPower.map k (angular (normal K x)).toLinearMap (e (normal K x)))⟫) ?_
      (by norm_num [Real.volume_real_Icc])
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have ht' := zero_lt_one.trans_le ht.1
  have hm := N.sub_W (subset_closure (N.base (ψ K x t) _ ht _ hj (gradient_at_ψ hi hs he hx ht')))
  have hr := N.away _ hm
  rw [ψ,gauge_ray hi hx (mul_pos ht' (normal_inner_pos hi hx))] at hr
  have hp := ray_local hi hx (mul_pos ht' (normal_inner_pos hi hx)) N.lift hr
  have ha : raw α (ψ K x t) = raw (weakPull N.Γ (pull a η)) (ψ K x t) := congrArg _ (heq hm)
  rw [shell_at_ψ hi hs he hx hd ht',ha]
  exact ray_shear hi hs he hx ht' hp hdv a η hu hv _

include hi hs he hx hd in
omit [Fact (finrank ℝ (E n) = n-1+1)] in
theorem boundaryValue_zero (h : e (normal K x) = 0) : boundaryValue K α e x = 0 := by
  unfold boundaryValue
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [shell_at_ψ hi hs he hx hd (zero_lt_one.trans_le ht.1),h,map_zero,inner_zero_right]
  rfl

include hi hs he hx hd heq in
private theorem point_bound (hj : normal K x ∈ J) (hdv : DifferentiableAt ℝ v x)
    {u : U n} (hu : u ∈ A) (hv : u.val = v x)
    (hq : 0 ≤ q (normal K x)) (hf : q (normal K x) ≤ f (normal K x) ^ (k+1))
    (ξ : closedForms (𝓡 (n-1)) A k)
    (he' : e (normal K x) = q (normal K x) • normalVector ξ (normal K x))
    {g : ℝ} (hg : ∀ w : Blade n k, f (normal K x)^(k+1) *
       ⟪normalVector η u, exteriorPower.map k (fderiv ℝ v x).toLinearMap w⟫^2 ≤
       g * ⟪curvature Y k x w,w⟫) :
    boundaryValue K α e x ^ 2 ≤ g * mixed Y q ξ ξ (normal K x,x) := by
  let w := normalVector ξ (normal K x)
  let z := exteriorPower.map k (angular (normal K x)).toLinearMap w
  let b := ⟪normalVector η u, exteriorPower.map k (fderiv ℝ v x).toLinearMap z⟫
  have h : q (normal K x) * b^2 ≤ g * ⟪curvature Y k x w,w⟫ := by
    refine ((mul_le_mul_of_nonneg_right hf (sq_nonneg b)).trans (hg z)).trans_eq ?_
    rw [curvature_angular hi hs he hx hd w]
  rw [boundaryValue_eq N hi hs he hx hd a η heq hj hdv hu hv,he',map_smul,map_smul]
  erw [real_inner_smul_right]
  change (q (normal K x) * b)^2 ≤ g * (q (normal K x) * ⟪curvature Y k x w,w⟫)
  calc
    _ = q (normal K x) * (q (normal K x) * b^2) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left h hq).trans_eq (mul_left_comm _ _ _)

variable (hJ : IsCompact J) (hJD : J ⊆ D) (hDA : D ≤ A)
  (hq : Continuous q) (hp : ∀ u, 0 ≤ q u) (h₀ : EqOn q 0 Jᶜ)
  (hf : ∀ u ∈ D, q u ≤ f u ^ (k+1))
  (V : E n → U n) (hv : ∀ z ∈ bundle K, z.1 ∈ D → (V z.2).val = v z.2 ∧ V z.2 ∈ A)
  (g : U n × E n → ℝ) (hg : IntegrableOn g (Prod.fst ⁻¹' J) (joint K))
  (hg₁ : ∀ᵐ z ∂joint K, z.1 ∈ D → 0 ≤ g z ∧ DifferentiableAt ℝ v z.2 ∧
    ∀ w : Blade n k, (f z.1)^(k+1) *
      ⟪normalVector η (V z.2), exteriorPower.map k (fderiv ℝ v z.2).toLinearMap w⟫^2 ≤
        g z * ⟪curvature Y k z.2 w,w⟫)

include hn hi hs he heq hJ hJD hDA hq hp h₀ hf hv hg hg₁

theorem original_bound (ξ : closedForms (𝓡 (n-1)) A k)
    (he' : ∀ u, e u = q u • normalVector ξ u) :
    (∫ x, boundaryValue K α e x ∂surf K) ≤ Real.sqrt
      ((∫ z in Prod.fst ⁻¹' J, g z ∂joint K) * action K Y q univ (normalVector ξ)) := by
  let G := (Prod.fst ⁻¹' J).indicator g
  have hi' : (interior (K:Set (E n))).Nonempty := ⟨0,hi⟩
  have hm := ae_pair hn hi'
  have hμ : MeasurableSet (Prod.fst ⁻¹' J : Set (U n × E n)) := measurable_fst hJ.measurableSet
  have hb : Integrable G (joint K) := hg.integrable_indicator hμ
  have hc := mixed_integrable hn hs he hi' hq hJ (hJD.trans hDA) h₀ ξ ξ
  have hgi := ae_of_ae_map hm hg₁
  have hP : ∀ᵐ x ∂surf K, 0 ≤ G (normal K x,x) := by
    filter_upwards [hgi] with x hx
    by_cases hu : normal K x ∈ J
    · rw [show G (normal K x,x) = g (normal K x,x) from indicator_of_mem
        (show (normal K x,x) ∈ Prod.fst ⁻¹' J from hu) _]
      exact (hx (hJD hu)).1
    · rw [show G (normal K x,x) = 0 from indicator_of_notMem
        (show (normal K x,x) ∉ Prod.fst ⁻¹' J from hu) _]
  have hΓ : ∀ᵐ x ∂surf K, DifferentiableAt ℝ (gauss Y) x := by
    rw [he] at hi' ⊢
    exact gauss_ae_surf hn hs hi'
  have hQ : ∀ᵐ x ∂surf K, 0 ≤ mixed Y q ξ ξ (normal K x,x) := by
    filter_upwards [ae_frontier K,hΓ] with x hx hd
    have hb : (normal K x,x) ∈ bundle (Y+s • unitBall n) := by
      rw [← he]
      exact mem_bundle_iff.mpr (normal_spec hi' hx)
    have h₀ : 0 < coreDist Y x := by rw [coreDist_eq hs.le hb]; exact hs
    exact mul_nonneg (hp _) ((curvature_positive h₀ hd k).2 _)
  apply Real.le_sqrt_of_sq_le
  rw [mixed_self,← integral_indicator hμ,
    show (Prod.fst ⁻¹' J).indicator g = G from rfl,joint,
    integral_map hm hb.aestronglyMeasurable,integral_map hm hc.aestronglyMeasurable]
  refine integral_product_sq (Integrable.comp_aemeasurable hb hm)
    (Integrable.comp_aemeasurable hc hm) hP hQ ?_
  filter_upwards [hgi,ae_frontier K,hΓ,hP,hQ] with x hx hfx hd hP' hQ'
  by_cases hu : normal K x ∈ J
  · have hu' := hJD hu
    obtain ⟨hV,hV'⟩ := hv (normal K x,x) (mem_bundle_iff.mpr (normal_spec hi' hfx)) hu'
    obtain ⟨_,hdv,hv'⟩ := hx hu'
    have hG : G (normal K x,x) = g (normal K x,x) :=
      indicator_of_mem (show (normal K x,x) ∈ Prod.fst ⁻¹' J from hu) _
    simp only [hG]
    exact point_bound N hi hs he hfx hd a η heq hu hdv hV' hV (hp _) (hf _ hu') ξ (he' _) hv'
  · have hx' : e (normal K x) = 0 := by rw [he',h₀ hu,Pi.zero_apply,zero_smul]
    rw [boundaryValue_zero hi hs he hfx hd hx',zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact mul_nonneg hP' hQ'

theorem mixed_bound (hk : 1 ≤ k) (ha : Controlled (potential K) α g')
    (ξ : closedForms (𝓡 (n-1)) A k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ),
      (∫ z, q z.1 * ⟪curvature Y k z.2 (average (potential K) h α z.1),normalVector ξ z.1⟫ ∂joint K)
       < Real.sqrt ((∫ z in Prod.fst ⁻¹' J, g z ∂joint K)*action K Y q univ (normalVector ξ)) + ε := by
  obtain ⟨ω,hω,hω'⟩ := extend_blade hJ A.isOpen (hJD.trans hDA) (normalVector_continuous ξ)
  let e := fun u => q u • ω u
  have hc : Continuous e := hq.smul hω
  have hzero : EqOn e 0 Jᶜ := by
    intro u hu
    simp only [e,h₀ hu,Pi.zero_apply,zero_smul]
  have hw (u) : e u = q u • normalVector ξ u := by
    by_cases hu : u ∈ J
    · unfold e; rw [hω' hu]
    · simp only [e,h₀ hu,Pi.zero_apply,zero_smul]
  have hb := boundary_limit N hi hs he hc hzero hn hk ha a η heq
  obtain ⟨C,hC⟩ := raw_bound ha
  have hj := shellPair_integrable hi hs he hc (raw_measurable ha.measurable)
    ⟨C,fun _ _ => hC _⟩
  have hs' := (ψ_integral hn hi hs he zero_lt_one (by norm_num : (1:ℝ) ≤ 2) hj).2
  have hL := original_bound N hn hi hs he a η heq hJ hJD hDA hq hp h₀ hf V hv g hg hg₁ ξ hw
  have he' := hs'.trans_le hL
  filter_upwards [hb.eventually (gt_mem_nhds (he'.trans_lt (lt_add_of_pos_right _ hε)))]
    with h hh
  refine lt_of_eq_of_lt (integral_congr_ae ?_) hh
  filter_upwards with z
  rw [hw]
  erw [real_inner_smul_right]

end
end Dar.Gibbs
