module

public import Dar.RayDensity
public import Dar.RayBand

@[expose] public section

/-!
# The normal form in the gauge metric
-/

open Set ConvexBody TopologicalSpace Module MeasureTheory TauCeti Filter Metric exteriorPower
open scoped RealInnerProductSpace Pointwise NNReal Manifold Topology

namespace Dar.Boundary.Smoothing
open Competitor Vanishing

noncomputable section

variable {n k : ℕ} [NeZero n] {K Y : ConvexBody (E n)} {x : E n}
  {r s t : ℝ} {Γ v : E n → E n} {M : ℝ≥0}

variable (hi : (0:E n) ∈ interior (K : Set (E n))) (hs : 0 < s)
  (he : K = Y+s • unitBall n) (hx : x ∈ frontier (K : Set (E n))) (ht : 0 < t)

include hi hs he in
theorem radial_ae_diff (hn : 2 ≤ n) {a b : ℝ} (ha : 0 < a) (hb : a ≤ b) :
    ∀ᵐ y ∂volume, y ∈ gaugeBand K a b →
      DifferentiableAt ℝ (gauss Y) (Boundary.radial K y) := by
  have hm : MeasurableSet {y | DifferentiableAt ℝ (gauss Y) (Boundary.radial K y)} :=
    (measurableSet_of_differentiableAt ℝ (gauss Y)).preimage (radial_measurable hi)
  have hd : ∀ᵐ x ∂surf K, DifferentiableAt ℝ (gauss Y) x := by
    subst K
    exact gauss_ae_surf hn hs ⟨0,hi⟩
  rw [← ae_restrict_iff' (measurable_band hi a b),gauge_ae_iff hn hi hs he ha hb hm]
  filter_upwards [RadialParameter.base_ae K a b,Measure.quasiMeasurePreserving_fst.ae hd]
    with p hp hp'
  rwa [radial_smul _ _ (ha.trans_le hp.2.1),radial_fixed hi hp.1]

include hi in
theorem norm_band {a b R : ℝ} (hr : 0 < r) (hR : 0 < R)
    (h₁ : ball (0:E n) r ⊆ (K : Set (E n)))
    (h₂ : (K : Set (E n)) ⊆ closedBall 0 R) {y : E n} (ha : 0 < a)
    (hy : a ≤ ‖y‖) (hy' : ‖y‖ ≤ b) :
    y ∈ gaugeBand K (a/R) (b/r+a/R) := by
  have hn := norm_pos_iff.mp (ha.trans_le hy)
  have hp := radial_gauge_pos hi hn
  have hf := radial_mem_frontier hi hn
  have hl := (frontier_support_lower hr h₁ hf).trans (height_le_norm K _)
  have hu := mem_closedBall_zero_iff.mp (h₂ (K.isClosed.frontier_subset hf))
  have h := congrArg norm (gauge_radial hi hn)
  rw [norm_smul,Real.norm_of_nonneg hp.le] at h
  exact ⟨(div_le_iff₀ hR).mpr (hy.trans (h.ge.trans (mul_le_mul_of_nonneg_left hu hp.le))),
    le_add_of_le_of_nonneg ((le_div_iff₀ hr).mpr
      ((mul_le_mul_of_nonneg_left hl hp.le).trans (h.le.trans hy'))) (by positivity)⟩

variable [Fact (finrank ℝ (E n) = n-1+1)] {A : Opens (U n)}

include hi hs he hx ht in
theorem ray_form_energy (hd : DifferentiableAt ℝ (gauss Y) x)
    (a₀ : A) (η : closedForms (𝓡 (n-1)) A k) (hu : normal K x ∈ A)
    {g : ℝ} {G : E n → ℝ} (hg : 0 ≤ g)
    (hb : ⟪curvature Y k x (normalVector η (normal K x)),normalVector η (normal K x)⟫ ≤ g)
    (hG : g * (⟪(normal K x).val,x⟫ / t^2)^k ≤ G (t • x)) :
    Gibbs.EnergyAt (potential K) (rayForm K a₀ η) G (t • x) := by
  have hn : t • x ≠ 0 := smul_ne_zero ht.ne' (fun h => hx.2 (h.symm ▸ hi))
  have hp : rayGauss K =ᶠ[𝓝 (t • x)] gauss Y ∘ Boundary.radial K := by
    filter_upwards [eventually_ne_nhds hn] with y hy using rayGauss_radial hi hs he hy
  have hz : (normal K x,x) ∈ bundle (Y+s • unitBall n) := by
    rw [← he]
    exact mem_bundle_iff.mpr (normal_spec ⟨0,hi⟩ hx)
  have hc := curvature_positive (show 0 < coreDist Y x by rwa [coreDist_eq hs.le hz]) hd k
  apply ray_energy hi hs he hx ht hp hd hd a₀ η hu (frontier_gauss hi hs he hx).symm
    zero_lt_one hg _ (by simpa only [one_pow,div_one] using hG)
  intro ξ
  rw [one_pow,one_mul]
  exact (Intersection.positive_cauchy hc _ ξ).trans (mul_le_mul_of_nonneg_right hb (hc.2 ξ))

end
end Dar.Boundary.Smoothing
