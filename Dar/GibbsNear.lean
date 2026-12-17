module

public import Dar.GibbsSlope
public import Dar.GibbsEnvelope

@[expose] public section

/-!
# Uniform estimates on the image of the regularization
-/

open Set Filter Metric Topology
open scoped RealInnerProductSpace NNReal

namespace Dar.Gibbs
open Competitor

namespace Potential

variable {n : ℕ} {F : E n → ℝ} {x y u : E n} {h : ℝ} (H : Potential F)
include H

theorem compact_preimage (hf : F 0 = 0) {S : Set (E n)} (hS : IsCompact S) :
    IsCompact (gradient F ⁻¹' S) := by
  obtain ⟨R,hR,hb⟩ := hS.isBounded.exists_pos_norm_le
  obtain ⟨c,hc,hg⟩ := H.growth
  obtain ⟨L,hL⟩ := H.lip
  refine (isCompact_closedBall (0:E n) (R/c)).of_isClosed_subset
    (hS.isClosed.preimage hL.continuous) ?_
  intro x hx
  rw [mem_closedBall_zero_iff,le_div_iff₀ hc]
  have hm := H.minimizes x 0
  rw [hf,inner_zero_right] at hm
  have hv := (real_inner_le_norm (gradient F x) x).trans
    (mul_le_mul_of_nonneg_right (hb _ hx) (norm_nonneg _))
  rcases (norm_nonneg x).eq_or_lt with he|he
  · rw [← he,zero_mul]
    exact hR.le
  apply le_of_mul_le_mul_right _ he
  nlinarith only [hg x,hm,hv]

variable [NeZero n]

theorem uniform_near {ε : ℝ} (hε : 0 < ε) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h ∈ Ioc 0 h₀, ∀ z ∈ noiseBall n,
      (∀ u, dist (gradient F (T F h z u)) u < ε) ∧
      ∀ s ∈ Icc (0:ℝ) 1, ∀ y, dist (gradient F (mix F h s y z)) (gradient F y) < ε := by
  obtain ⟨h₀,h₀p,hh⟩ := H.uniform_slope hε
  obtain ⟨c,hc,hg⟩ := H.growth
  refine ⟨h₀,h₀p,?_⟩
  intro h hh' z hz
  have ht := fun u => H.T_in_zone hh'.1 u (mem_closedBall_zero_iff.mp hz)
  constructor
  · intro u
    obtain ⟨y,hy⟩ := exists_minimizer H.diff.continuous hc hg u
    exact hh h hh' u y _ hy (H.zone_patch hh'.1 hy (ht u)).depth
  intro s hs y
  rcases hs.1.eq_or_lt with he|he
  · simpa [← he,mix] using hε
  apply hh h hh' _ y _ (H.minimizes y)
  have hd := H.segment_excess hh'.1 (H.minimizes y) (ht _) he hs.2 0
    (by rw [norm_zero]; have := innerSize_pos n; positivity)
  rw [map_zero,add_zero] at hd
  exact hd.trans (mul_le_of_le_one_left (height_pos n).le hs.2)

end Potential
end Dar.Gibbs
