module

public import Dar.GibbsShear
public import Dar.GibbsShell

@[expose] public section

/-!
# The mixed boundary integral as a test in the annulus
-/

open Set MeasureTheory Filter Module TauCeti exteriorPower ConvexBody Metric Topology TopologicalSpace
open scoped RealInnerProductSpace Pointwise Manifold

namespace Dar.Gibbs
open Competitor Boundary Boundary.Smoothing Vanishing

noncomputable section

variable {n k : ℕ} [NeZero n] {K Y : ConvexBody (E n)} {s t h : ℝ}
  {x : E n} {α : E n → Form n k} {g : E n → ℝ} {ξ : U n → Blade n k}

def raw (α : E n → Form n k) (y : E n) := (alternatingFormEquiv (E n) k).symm (α y)

omit [NeZero n] in
theorem raw_measurable (ha : Measurable α) : Measurable (raw α) :=
  (alternatingFormEquiv (E n) k).symm.toLinearMap.continuous_of_finiteDimensional.measurable.comp ha

omit [NeZero n] in
theorem raw_bound {F : E n → ℝ} (ha : Controlled F α g) :
    ∃ C : ℝ, ∀ y, ‖raw α y‖ ≤ C := by
  obtain ⟨B,hB⟩ := ha.bounded
  let L := (alternatingFormEquiv (E n) k).symm.toLinearMap.toContinuousLinearMap
  exact ⟨‖L‖*B, fun y => (L.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (hB y) (norm_nonneg L))⟩

variable (hn : 2 ≤ n) (hi : (0:E n) ∈ interior (K : Set (E n))) (hs : 0 < s)
  (he : K = Y+s • unitBall n) (hx : x ∈ frontier (K : Set (E n)))
  (hd : DifferentiableAt ℝ (gauss Y) x)

theorem pair_measurable {w : U n → Blade n k} (hξ : Continuous ξ)
    (hw : AEStronglyMeasurable (fun z => w z.1) (joint K)) :
    AEStronglyMeasurable (fun z => ⟪curvature Y k z.2 (w z.1),ξ z.1⟫) (joint K) := by
  have hc : Continuous (fun p : CurvatureOp n k × Blade n k => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  exact (hc.comp_aestronglyMeasurable₂
    ((measurable_curvature Y k).comp measurable_snd).aestronglyMeasurable hw).inner
      (hξ.measurable.comp measurable_fst).aestronglyMeasurable

include hi hs he

theorem ψ_mem (hx : x ∈ frontier (K : Set (E n))) (ht : t ∈ Icc (1:ℝ) 2) :
    ψ K x t ∈ annulus K 1 2 := by
  have ht' := zero_lt_one.trans_le ht.1
  change ‖gradient (potential K) (ψ K x t)‖ ∈ Icc (1:ℝ) 2
  rw [gradient_at_ψ hi hs he hx ht',norm_smul_of_nonneg ht'.le,norm_eq_of_mem_sphere,mul_one]
  exact ht

include hn in
theorem shell_transfer {B : E n → Blade n k} (hξ : Continuous ξ) (hm : Measurable B)
    (hb : ∃ C : ℝ, ∀ y ∈ annulus K 1 2, ‖B y‖ ≤ C)
    {f : U n × E n → ℝ} (hf : AEStronglyMeasurable f (joint K))
    (eq : ∀ᵐ x ∂surf K, f (normal K x,x) = ∫ t in Icc (1:ℝ) 2,
      ⟪B (ψ K x t), exteriorPower.map k (shear K x t).toLinearMap (ξ (normal K x))⟫) :
    ∫ z, f z ∂joint K = ∫ y in annulus K 1 2, shellPair K ξ B y := by
  have hb' := shellPair_integrable hi hs he hξ hm hb
  have h₁ := (ψ_integral hn hi hs he zero_lt_one (by norm_num : (1:ℝ) ≤ 2) hb').2
  have hg : ∀ᵐ x ∂surf K, DifferentiableAt ℝ (gauss Y) x := by
    rw [he] at hi ⊢
    exact gauss_ae_surf hn hs ⟨0,hi⟩
  rw [h₁,joint,integral_map (ae_pair hn ⟨0,hi⟩) hf]
  apply integral_congr_ae
  filter_upwards [eq,ae_frontier K,hg] with x hq hx hd
  rw [hq]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact (shell_at_ψ hi hs he hx hd (zero_lt_one.trans_le ht.1) ξ B).symm

include hx hd in
theorem curvature_symm (b v : Blade n k) :
    ⟪curvature Y k x b,v⟫ = ⟪b,curvature Y k x v⟫ := by
  have hb : (normal K x,x) ∈ bundle (Y+s • unitBall n) := by
    rw [← he]
    exact mem_bundle_iff.mpr (normal_spec ⟨0,hi⟩ hx)
  have h₀ : 0 < coreDist Y x := by rw [coreDist_eq hs.le hb]; exact hs
  exact (curvature_positive h₀ hd k).isSymmetric _ _

include hx hd in
theorem slice_identity (hh : 0 < h) (ha : Controlled (potential K) α g)
    (ht : t ∈ Icc (1:ℝ) 2) (v : Blade n k) :
    ⟪sliceVector (potential K) h α (normal K x) t, curvature Y k x v⟫ =
    ⟪ambient (potential K) h α (ψ K x t), exteriorPower.map k (shear K x t).toLinearMap v⟫ := by
  have H := gauge_potential hi hs he
  have ht' := zero_lt_one.trans_le ht.1
  have hv : v ∈ Submodule.span ℝ (range (ιMulti ℝ k (M := E n))) := by simp [ιMulti_span]
  induction hv using Submodule.span_induction with
  | zero => simp
  | add b c _ _ hb hc => simp only [map_add,inner_add_right,hb,hc]
  | smul r b _ hb =>
    simp only [map_smul]
    erw [real_inner_smul_right,real_inner_smul_right,hb]
  | mem b hb =>
    obtain ⟨w,rfl⟩ := hb
    change ⟪_,exteriorPower.map k (shape Y x).toLinearMap (ιMulti ℝ k w)⟫ = _
    rw [map_apply_ιMulti,map_apply_ιMulti,
      H.slice_apply hh ha _ ht,H.ambient_apply hh ha.measurable ha.bounded]
    apply integral_congr_ae
    filter_upwards with z
    rw [flow,Function.comp_apply,gradient_at_ψ hi hs he hx ht']
    apply congrArg (fun w => ζ n z * α (T (potential K) h z (t • (normal K x).val)) w)
    funext i
    change t • fderiv ℝ (T (potential K) h z) (t • (normal K x).val)
      (angular (normal K x) (shape Y x (w i))) =
      fderiv ℝ (T (potential K) h z) (gradient (potential K) (ψ K x t))
        (fderiv ℝ (gradient (potential K)) (ψ K x t) (shear K x t (w i)))
    rw [(shape_on_tangent hi hs he hx hd).2.2,gradient_at_ψ hi hs he hx ht',
      hessian_shear hi hs he hx hd ht',map_smul]

include hn in
theorem average_identity (hh : 0 < h) (ha : Controlled (potential K) α g) (hξ : Continuous ξ) :
    (∫ z, ⟪curvature Y k z.2 (average (potential K) h α z.1),ξ z.1⟫ ∂joint K) =
      ∫ y in annulus K 1 2, shellPair K ξ (ambient (potential K) h α) y := by
  have H := gauge_potential hi hs he
  refine shell_transfer hn hi hs he hξ (H.ambient_measurable hh ha.measurable)
    (H.ambient_bound hh ha.bounded (compact_annulus hi hs he)) ?_ ?_
  · exact pair_measurable hξ
      ((H.average_measurable hh ha.measurable).comp measurable_fst).aestronglyMeasurable
  have hg : ∀ᵐ x ∂surf K, DifferentiableAt ℝ (gauss Y) x := by
    rw [he] at hi ⊢
    exact gauss_ae_surf hn hs ⟨0,hi⟩
  filter_upwards [ae_frontier K,hg] with x hx hd
  rw [curvature_symm hi hs he hx hd,H.average_eq hh ha,
    vector_integral_inner (H.slice_integrable hh ha _)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact slice_identity hi hs he hx hd hh ha ht _

variable [Fact (finrank ℝ (E n) = n-1+1)] {A : Opens (U n)}

include hx in
theorem ray_shear {Γ v : E n → E n} (ht : 0 < t)
    (hp : Γ =ᶠ[𝓝 (ψ K x t)] v ∘ Boundary.radial K) (hdv : DifferentiableAt ℝ v x)
    (a : A) (η : closedForms (𝓡 (n-1)) A k) {u : U n} (hu : u ∈ A) (hv : u.val = v x)
    (w : Blade n k) :
    ⟪raw (weakPull Γ (pull a η)) (ψ K x t), exteriorPower.map k (shear K x t).toLinearMap w⟫ =
      ⟪normalVector η u, exteriorPower.map k (fderiv ℝ v x).toLinearMap
        (exteriorPower.map k (angular (normal K x)).toLinearMap w)⟫ := by
  have hw : w ∈ Submodule.span ℝ (range (ιMulti ℝ k (M := E n))) := by simp [ιMulti_span]
  induction hw using Submodule.span_induction with
  | zero => simp
  | add b c _ _ hb hc => simp only [map_add,inner_add_right,hb,hc]
  | smul r b _ hb =>
    simp only [map_smul]
    erw [real_inner_smul_right,real_inner_smul_right,hb]
  | mem b hb =>
    obtain ⟨e,rfl⟩ := hb
    have hm : fderiv ℝ (Boundary.radial K) (ψ K x t) ∘ (shear K x t).toLinearMap ∘ e =
        (angular (normal K x)).toLinearMap ∘ e :=
      funext fun i => radial_shear hi hs he hx ht (e i)
    rw [map_apply_ιMulti,raw,inner_alternatingFormEquiv_symm_ιMulti,
      map_apply_ιMulti (angular (normal K x)).toLinearMap]
    exact (ray_pull hi hs he hx (mul_pos ht (normal_inner_pos hi hx)) hp hdv a η hu hv _).trans
      (congrArg (fun l => ⟪normalVector η u, exteriorPower.map k (fderiv ℝ v x).toLinearMap
        (ιMulti ℝ k l)⟫) hm)

include hn in
theorem ray_identity (ha : Controlled (potential K) α g) (hξ : Continuous ξ)
    (a : A) (η : closedForms (𝓡 (n-1)) A k)
    (heq : ∀ y ∈ annulus K 1 2, ξ (normal K (Boundary.radial K y)) ≠ 0 →
      normal K (Boundary.radial K y) ∈ A ∧ α y = rayForm K a η y) :
    (∫ z, ⟪curvature Y k z.2 (normalVector η z.1),ξ z.1⟫ ∂joint K) =
      ∫ y in annulus K 1 2, shellPair K ξ (raw α) y := by
  have hq {x : E n} {t : ℝ} (hx : x ∈ frontier (K : Set (E n))) (ht : t ∈ Icc (1:ℝ) 2)
      (hv : ξ (normal K x) ≠ 0) :
      normal K x ∈ A ∧ α (ψ K x t) = rayForm K a η (ψ K x t) := by
    have hm := heq _ (ψ_mem hi hs he hx ht)
    have hr : Boundary.radial K (ψ K x t) = x := by
      rw [ψ,radial_smul _ _ (mul_pos (zero_lt_one.trans_le ht.1)
        (normal_inner_pos hi hx)),radial_fixed hi hx]
    rw [hr] at hm
    exact hm hv
  obtain ⟨C,hC⟩ := raw_bound ha
  refine shell_transfer hn hi hs he hξ (raw_measurable ha.measurable)
    ⟨C,fun _ _ => hC _⟩ ?_ ?_
  · let w := (A : Set (U n)).indicator (normalVector η)
    have hw : AEStronglyMeasurable (fun z => w z.1) (joint K) := by
      have hq : (fun z : U n × E n => w z.1) = (Prod.fst ⁻¹' (A : Set (U n))).indicator
          (fun z => normalVector η z.1) := rfl
      rw [hq,aestronglyMeasurable_indicator_iff (measurable_fst A.isOpen.measurableSet)]
      exact ((normalVector_continuous η).comp continuous_fst.continuousOn
        (fun _ hz => hz)).aestronglyMeasurable (measurable_fst A.isOpen.measurableSet)
    refine (pair_measurable (Y:=Y) hξ hw).congr ?_
    filter_upwards [joint_bundle hn ⟨0,hi⟩] with z hz
    by_cases hv : ξ z.1 = 0
    · simp [hv]
    have hu : z.1 ∈ A := by
      have he' := normal_eq_of_bundle (u:=z.1) ⟨0,hi⟩ ⟨s,Y,hs,he⟩ hz
      rw [←he'] at hv ⊢
      exact (hq (mem_bundle_iff.mp hz).mem_frontier (left_mem_Icc.mpr (by norm_num : (1:ℝ) ≤ 2)) hv).1
    rw [show w z.1 = normalVector η z.1 from indicator_of_mem hu _]
  have hg : ∀ᵐ x ∂surf K, DifferentiableAt ℝ (gauss Y) x := by
    rw [he] at hi ⊢
    exact gauss_ae_surf hn hs ⟨0,hi⟩
  filter_upwards [ae_frontier K,hg] with x hx hd
  rw [curvature_symm hi hs he hx hd]
  refine Eq.trans (b:=∫ _ : ℝ in Icc 1 2,
    ⟪normalVector η (normal K x),curvature Y k x (ξ (normal K x))⟫) ?_ ?_
  · norm_num [Real.volume_real_Icc]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  by_cases hv : ξ (normal K x) = 0
  · simp [hv]
  obtain ⟨hu,he'⟩ := hq hx ht hv
  have ht' := zero_lt_one.trans_le ht.1
  have hy : ψ K x t ≠ 0 := annulus_ne_zero hi hs he (ψ_mem hi hs he hx ht)
  have hp : rayGauss K =ᶠ[𝓝 (ψ K x t)] gauss Y ∘ Boundary.radial K := by
    filter_upwards [eventually_ne_nhds hy] with y hy using rayGauss_radial hi hs he hy
  have hw : raw α (ψ K x t) = raw (rayForm K a η) (ψ K x t) := congrArg _ he'
  rw [hw,rayForm,ray_shear hi hs he hx ht' hp hd a η hu (frontier_gauss hi hs he hx).symm]
  have h₀ := (shape_on_tangent hi hs he hx hd).2.1
  have hc : (shape Y x).toLinearMap.comp (angular (normal K x)).toLinearMap =
      (shape Y x).toLinearMap := by
    ext e : 1
    change shape Y x (angular (normal K x) e) = shape Y x e
    rw [angular_apply,map_sub,map_smul,h₀,smul_zero,sub_zero]
  change ⟪_,_⟫ = ⟪_,exteriorPower.map k (shape Y x).toLinearMap
    (exteriorPower.map k (angular (normal K x)).toLinearMap _)⟫
  rw [← LinearMap.comp_apply,← exteriorPower.map_comp,hc]
  rfl

end
end Dar.Gibbs
