module

public import Dar.ShellPatch
public import Dar.NormalAverage
public import Dar.GibbsRange
public import Dar.GibbsData

@[expose] public section

/-!
# Smooth representatives for a regularized normal field

The rays in the fixed patch stay away from zero. Consequently the
normal composed with each perturbed map is smooth near the sphere,
and averaging its pullback preserves the prescribed period class
up to arbitrary uniform error on the patch.
-/

open TauCeti Module Set Filter Topology MeasureTheory Metric ConvexBody TopologicalSpace
open scoped RealInnerProductSpace NNReal Pointwise Manifold ContDiff

namespace Dar.Boundary.Smoothing
open Competitor Vanishing Gibbs

theorem Scale.represent {n k : ℕ} [NeZero n] [Fact (finrank ℝ (E n) = n-1+1)]
    {K Y : ConvexBody (E n)} {s a b h : ℝ} {A : Opens (U n)} {B D : Set (U n)}
    (σ : Scale K A B D a b h) (hi : (0:E n) ∈ interior (K : Set (E n))) (hs : 0<s)
    (he : K=Y+s • unitBall n) (hc : K.IsC2Plus)
    (hd : Forms.Projective.Pole.SmoothAway K.innerSupportFun)
    (hB : IsCompact B) (hb : B ⊆ A) (hk : 1≤k)
    (a₀ : A) (η : closedForms (𝓡 (n-1)) A k) {α : E n → Gibbs.Form n k}
    (ha : EqOn α (rayForm K a₀ η) (rayDomain K a b D)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ θ : closedForms (𝓡 (n-1)) A k, periods (𝓡 (n-1)) A hk θ = periods (𝓡 (n-1)) A hk η ∧
      ∀ u ∈ B, ‖normalVector θ u - Gibbs.average (potential K) h α u‖ ≤ δ := by
  let S := Icc (1:ℝ) 2 ×ˢ noiseBall n
  have hS : IsCompact S := isCompact_Icc.prod (noiseBall_compact n)
  have hμ : ∀ᵐ p ∂noiseMeasure n, p ∈ S := ae_noise n
  let H := gauge_potential hi hs he
  let R := radiusMap (potential K) h
  let L := fun p => rayGauss K ∘ R p
  have hG (p) (hp : p ∈ S) (u : U n) : ContDiffAt ℝ ∞ (rayGauss K) (R p u.val) :=
    smooth_rayGauss hi hs he hc hd (σ.radius_ne p hp u)
  have hp (p) (hp : p ∈ S) (u : U n) : ContDiffAt ℝ ∞ (L p) u.val :=
    (hG p hp u).comp _ (H.radiusMap_smooth σ.positive p).contDiffAt
  have heq (p) (hp : p ∈ S) (u : U n) :
      fderiv ℝ (L p ∘ NormedSpace.normalize) u.val =
      (fderiv ℝ (rayGauss K) (R p u.val)).comp
        (fderiv ℝ (R p ∘ NormedSpace.normalize) u.val) := by
    have h₁ : DifferentiableAt ℝ (R p ∘ NormedSpace.normalize) u.val :=
      ((H.radiusMap_smooth σ.positive p).differentiable (by simp) _).comp _
        ((smooth_normalize u).differentiableAt (by simp))
    have h₂ : DifferentiableAt ℝ (rayGauss K) ((R p ∘ NormedSpace.normalize) u.val) := by
      rw [Function.comp_apply,normalize_at_unit]
      exact (hG p hp u).differentiableAt (by simp)
    rw [show L p = rayGauss K ∘ R p from rfl,Function.comp_assoc,fderiv_comp _ h₂ h₁,
      Function.comp_apply,normalize_at_unit]
  let I : S × B → (ℝ × E n) × U n := fun q => (q.1.val,q.2.val)
  have hI : Continuous I := by unfold I; fun_prop
  have hR := (H.radiusMap_continuous σ.positive).comp hI
  have hv : Continuous (fun p : S × B => L p.1.val p.2.val.val) :=
    continuous_iff_continuousAt.mpr fun p =>
      (hG _ p.1.property p.2.val).continuousAt.comp (f:=fun p : S × B => R p.1.val p.2.val.val) hR.continuousAt
  have hf : Continuous (fun p : S × B =>
      fderiv ℝ (L p.1.val ∘ NormedSpace.normalize) p.2.val.val) := by
    simp_rw [fun p : S × B => heq _ p.1.property p.2.val]
    apply Continuous.clm_comp _ ((H.radiusMap_fderiv σ.positive).comp hI)
    exact continuous_iff_continuousAt.mpr fun p =>
      ((hG _ p.1.property p.2.val).continuousAt_fderiv (by simp)).comp (f:=fun p : S × B => R p.1.val p.2.val.val) hR.continuousAt
  obtain ⟨θ,hθ,hq⟩ := ray_average a₀ η hk hB hb hS hμ hp σ.cone hv hf hδ
  refine ⟨θ,hθ,fun u hu => ?_⟩
  have e : average (potential K) h α u = ∫ p, rayVector a₀ η (L p) u ∂noiseMeasure n := by
    apply integral_congr_ae
    filter_upwards [hμ] with p hp
    rw [← H.candidate_ray σ.positive a₀ η p u
      ((hG p hp u).differentiableAt (by simp))]
    unfold Gibbs.candidate
    rw [ha (σ.radius_mem p hp u hu)]
    rfl
  rw [e]
  exact hq u hu

end Dar.Boundary.Smoothing
