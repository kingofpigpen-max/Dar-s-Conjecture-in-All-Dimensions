module

public import Dar.GibbsDomination
public import Dar.GibbsRepresentative

@[expose] public section

/-!
# A bounded sequence of representatives

The two approximations have different roles. Smoothing the Lipschitz
map gives pointwise convergence of the averages. Replacing each
average by a finite combination restores the period constraint.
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

omit [NeZero n] [Fact (finrank ℝ (E n) = n-1+1)] in
theorem smooth_near (hΓ : LipschitzWith M Γ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ γ : ℕ → E n → E n, (∀ i, ContDiff ℝ ∞ (γ i)) ∧ (∀ i, LipschitzWith M (γ i)) ∧
      TendstoUniformly γ Γ atTop ∧
      (∀ x, DifferentiableAt ℝ Γ x →
        Tendsto (fun i => fderiv ℝ (γ i) x) atTop (𝓝 (fderiv ℝ Γ x))) ∧
      ∀ i x, dist (γ i x) (Γ x) < δ := by
  obtain ⟨f,hs,hl,hv,hd⟩ := smooth_lip hΓ
  obtain ⟨j,hj⟩ := eventually_atTop.1 (Metric.tendstoUniformly_iff.mp hv δ hδ)
  refine ⟨fun i => f (i+j),fun i => hs _,fun i => hl _,?_,fun x hx =>
    (hd x hx).comp (tendsto_add_atTop_nat j),?_⟩
  · exact Metric.tendstoUniformly_iff.mpr fun ε hε =>
      (tendsto_add_atTop_nat j).eventually (Metric.tendstoUniformly_iff.mp hv ε hε)
  · intro i x
    rw [dist_comm]
    exact hj (i+j) (Nat.le_add_left _ _) x

namespace Potential

variable (H : Potential F) (hh : 0 < h)
include H hh

theorem sequence_of_perturb (a : A) (η : closedForms (𝓡 (n-1)) A k) (hk : 1 ≤ k)
    (hS : IsCompact S) (hμ : ∀ᵐ p ∂noiseMeasure n, p ∈ S) (hJ : IsCompact J) (hJA : J ⊆ A)
    (hΓ : LipschitzWith M Γ)
    (hs : ∀ i, ContDiff ℝ ∞ (γ i))
    (hv : TendstoUniformly γ Γ atTop)
    (hd : ∀ x, DifferentiableAt ℝ Γ x →
      Tendsto (fun i => fderiv ℝ (γ i) x) atTop (𝓝 (fderiv ℝ Γ x)))
    (hc : ∀ i, ∀ p ∈ S, ∀ u ∈ J, ∀ t ∈ Icc (0:ℝ) 1,
      (1-t) • u.val+t • γ i (radiusMap F h p u.val) ∈ radialCone A)
    (hb : ∀ p ∈ S, ∀ u ∈ J, Γ (radiusMap F h p u.val) ∈ radialCone A)
    {C : ℝ} (hC : ∀ i, ∀ p ∈ S, ∀ u ∈ J, ‖perturb F h (γ i) a η p u‖ ≤ C) :
    ∃ ξ : ℕ → closedForms (𝓡 (n-1)) A k,
      (∀ i, periods (𝓡 (n-1)) A hk (ξ i) = periods (𝓡 (n-1)) A hk η) ∧
      (∃ D : ℝ, ∀ i, ∀ u ∈ J, ‖normalVector (ξ i) u‖ ≤ D) ∧
      ∀ u ∈ J, Tendsto (fun i => normalVector (ξ i) u) atTop
        (𝓝 (∫ p, perturb F h Γ a η p u ∂noiseMeasure n)) := by
  let ε := fun i : ℕ => 1 / ((i:ℝ)+1)
  have hε (i : ℕ) : 0 < ε i := by unfold ε; positivity
  choose ξ he he' using fun i => H.smooth_average hh a η hk hS hμ hJ hJA (hs i) (hc i) (hε i)
  let f (i : ℕ) (u : U n) := ∫ p, perturb F h (γ i) a η p u ∂noiseMeasure n
  refine ⟨ξ,he,⟨1+C,?_⟩,?_⟩
  · intro i u hu
    have h₁ : ‖f i u‖ ≤ C := by
      have h' : ∀ᵐ p ∂noiseMeasure n, ‖perturb F h (γ i) a η p u‖ ≤ C :=
        hμ.mono fun p hp => hC i p hp u hu
      simpa [f] using norm_integral_le_of_norm_le_const h'
    have h₂ : ε i ≤ 1 := div_le_self zero_le_one (le_add_of_nonneg_left (by positivity))
    exact (norm_le_norm_sub_add _ (f i u)).trans (add_le_add ((he' i u hu).trans h₂) h₁)
  · intro u hu
    have h₁ : Tendsto (fun i => normalVector (ξ i) u - f i u) atTop (𝓝 0) :=
      squeeze_zero_norm' (Eventually.of_forall fun i => he' i u hu)
        tendsto_one_div_add_atTop_nhds_zero_nat
    have h₂ := H.perturb_integral hh a η hS hμ hΓ hs hv hd
      (fun i p hp v hv => by simpa using hc i p hp v hv 1 (right_mem_Icc.mpr zero_le_one))
      hb hC hu
    simpa only [f,sub_add_cancel,zero_add] using h₁.add h₂

end Potential

end
end Dar.Gibbs
