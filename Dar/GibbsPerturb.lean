module

public import Dar.GibbsRadius
public import Dar.NormalAverage
public import Dar.SmoothLip

@[expose] public section

/-!
# Candidate values under a smooth perturbation

For fixed smoothing scale the endpoint differential is continuous
on the product of the noise set and the normal sphere. This gives
one bound for all smooth approximations to the Lipschitz map.
-/

open Set Filter Metric Topology MeasureTheory Module TauCeti TopologicalSpace
open scoped ContDiff RealInnerProductSpace NNReal Manifold

namespace Dar.Gibbs
open Competitor Vanishing

noncomputable section

variable {n k : ℕ} [NeZero n] [Fact (finrank ℝ (E n) = n-1+1)]
  {A : Opens (U n)} {F : E n → ℝ} {h : ℝ} {Γ : E n → E n} {M : ℝ≥0}
  {S : Set (ℝ × E n)} {J : Set (U n)} {W : Set (E n)}
  {γ : ℕ → E n → E n}

def perturb (F : E n → ℝ) (h : ℝ) (Γ : E n → E n)
    (a : A) (η : closedForms (𝓡 (n-1)) A k) (p : ℝ × E n) (u : U n) :=
  candidate F h (weakPull Γ (pull a η)) p u

def radiusD (F : E n → ℝ) (h : ℝ) (p : ℝ × E n) (u : U n) :=
  fderiv ℝ (radiusMap F h p ∘ NormedSpace.normalize) u.val

omit [NeZero n] in
theorem perturb_apply (a : A) (η : closedForms (𝓡 (n-1)) A k) (p : ℝ × E n) (u : U n) :
    perturb F h Γ a η p u =
      pullVector (pull a η (Γ (radiusMap F h p u.val)))
        ((fderiv ℝ Γ (radiusMap F h p u.val)).comp (radiusD F h p u)) := by
  unfold perturb candidate weakPull pullVector radiusD
  congr 1

omit [NeZero n] in
theorem perturb_limit (a : A) (η : closedForms (𝓡 (n-1)) A k) (p : ℝ × E n) (u : U n)
    (hc : Γ (radiusMap F h p u.val) ∈ radialCone A)
    (hv : Tendsto (fun i => γ i (radiusMap F h p u.val)) atTop
      (𝓝 (Γ (radiusMap F h p u.val))))
    (hd : Tendsto (fun i => fderiv ℝ (γ i) (radiusMap F h p u.val)) atTop
      (𝓝 (fderiv ℝ Γ (radiusMap F h p u.val)))) :
    Tendsto (fun i => perturb F h (γ i) a η p u) atTop (𝓝 (perturb F h Γ a η p u)) := by
  simp only [perturb_apply]
  have hb := (pull_smooth_cone a η hc).continuousAt.tendsto.comp hv
  have hD : Continuous (fun L : E n →L[ℝ] E n => L.comp (radiusD F h p u)) :=
    continuous_id.clm_comp continuous_const
  exact pullVector_continuous.continuousAt.tendsto.comp
    (hb.prodMk_nhds (hD.continuousAt.tendsto.comp hd))

namespace Potential
variable (H : Potential F) (hh : 0 < h)
include H hh

theorem perturb_continuous (a : A) (η : closedForms (𝓡 (n-1)) A k)
    (hΓ : ContDiff ℝ ∞ Γ)
    (hc : ∀ p ∈ S, ∀ u ∈ J, Γ (radiusMap F h p u.val) ∈ radialCone A) :
    ContinuousOn (fun q : (ℝ × E n) × U n => perturb F h Γ a η q.1 q.2) (S ×ˢ J) := by
  simp only [perturb_apply]
  intro q hq
  have hr := (H.radiusMap_continuous hh).continuousAt (x:=q)
  have ha : ContinuousAt (fun q : (ℝ × E n) × U n => pull a η (Γ (radiusMap F h q.1 q.2.val))) q :=
    (pull_smooth_cone a η (hc _ hq.1 _ hq.2)).continuousAt.comp
      (f:=fun q : (ℝ × E n) × U n => Γ (radiusMap F h q.1 q.2.val))
      (hΓ.continuous.continuousAt.comp hr)
  have hd := (hΓ.continuous_fderiv (by simp)).continuousAt.comp hr
  exact (pullVector_continuous.continuousAt.comp
    (ha.prodMk (hd.clm_comp (H.radiusMap_fderiv hh).continuousAt))).continuousWithinAt

end Potential

end
end Dar.Gibbs
