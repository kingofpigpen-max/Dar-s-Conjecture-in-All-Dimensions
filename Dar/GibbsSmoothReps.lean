module

public import Dar.GibbsCommon
public import Dar.GibbsSequence

@[expose] public section

/-!
# Smooth representatives on the prescribed compact set

The neighborhood is fixed before approximating the Lipschitz
map. The resulting representatives are closed on the original
open set and realize the original periods.
-/

open Set ConvexBody TopologicalSpace Module MeasureTheory TauCeti Filter Metric exteriorPower
open scoped RealInnerProductSpace Pointwise NNReal Manifold Topology

namespace Dar.Boundary.Smoothing
open Competitor Vanishing Gibbs

noncomputable section

variable {n k : ℕ} [NeZero n] {K Y : ConvexBody (E n)} {x : E n}
  {r s t : ℝ} {Γ v : E n → E n} {M : ℝ≥0}
variable {J : Set (U n)} {A D : Opens (U n)} {W : Set (E n)}

variable [Fact (finrank ℝ (E n) = n-1+1)]

namespace Neighborhood

variable (N : Neighborhood K v A D J) (H : Gibbs.Potential (potential K))
  {h : ℝ}

include H in
theorem smooth_reps (hJ : IsCompact J) (hJA : J ⊆ A) (a : A)
    (η : closedForms (𝓡 (n-1)) A k) (hk : 1 ≤ k) (hh : h ∈ Ioc 0 N.h₀)
    {α : E n → Gibbs.Form n k} (ha : EqOn α (Gibbs.weakPull N.Γ (pull a η)) N.W) :
    ∃ ξ : ℕ → closedForms (𝓡 (n-1)) A k,
      (∀ i, periods (𝓡 (n-1)) A hk (ξ i) = periods (𝓡 (n-1)) A hk η) ∧
      (∃ C : ℝ, ∀ i, ∀ u ∈ J, ‖normalVector (ξ i) u‖ ≤ C) ∧
      ∀ u ∈ J, Tendsto (fun i => normalVector (ξ i) u) atTop
        (𝓝 (Gibbs.average (potential K) h α u)) := by
  let S := Icc (1:ℝ) 2 ×ˢ noiseBall n
  have hS : IsCompact S := isCompact_Icc.prod (noiseBall_compact n)
  have hμ : ∀ᵐ p ∂noiseMeasure n, p ∈ S := ae_noise n
  let R := radiusMap (potential K) h
  have hr (p : ℝ × E n) (hp : p ∈ S) (u : U n) (hu : u ∈ J) :
      R p u.val ∈ N.W := N.radius_mem h hh _ hp.1 _ hp.2 u hu
  obtain ⟨M,hΓ⟩ := N.lip
  have hb := N.compact_W.image hΓ.continuous
  obtain ⟨δ,hδ,hb'⟩ := hb.exists_cthickening_subset_open (radialCone_open (m:=n-1) A)
    N.image.image_subset
  obtain ⟨γ,hs,hl,hv,hd,he⟩ := smooth_near hΓ (lt_min hδ N.ε_pos)
  have hc (i) (p) (hp : p ∈ S) (u : U n) (hu : u ∈ J) :=
    N.cone h hh _ hp.1 _ hp.2 u hu (γ i (R p u.val))
      ((he i _).trans_le (min_le_right _ _))
  obtain ⟨C,hC⟩ := H.perturb_bound hh.1 a η hS hJ hb.cthickening hb' M
  have hl' (i) (p) (hp : p ∈ S) (u) (hu : u ∈ J) :
      ‖Gibbs.perturb (potential K) h (γ i) a η p u‖ ≤ C := by
    apply hC _ (hl i) _ hp u hu
    apply thickening_subset_cthickening
    exact mem_thickening_iff.mpr ⟨_,⟨_,hr p hp u hu,rfl⟩,(he i _).trans_le (min_le_left _ _)⟩
  obtain ⟨ξ,hξ,hξ',ht⟩ := H.sequence_of_perturb hh.1 a η hk hS hμ hJ hJA hΓ hs hv hd hc
    (fun p hp u hu => N.image (hr p hp u hu)) hl'
  refine ⟨ξ,hξ,hξ',fun u hu => ?_⟩
  have heq : average (potential K) h α u =
      ∫ p, Gibbs.perturb (potential K) h N.Γ a η p u ∂noiseMeasure n := by
    apply integral_congr_ae
    filter_upwards [hμ] with p hp
    unfold Gibbs.perturb Gibbs.candidate
    rw [ha (hr p hp u hu)]
  rw [heq]
  exact ht u hu

end Neighborhood

end
end Dar.Boundary.Smoothing
