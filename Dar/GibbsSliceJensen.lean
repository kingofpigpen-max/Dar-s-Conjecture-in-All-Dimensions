module

public import Dar.GibbsFrame

@[expose] public section

/-!
# The quadratic estimate for an average over one unit of radius
-/

open Set Metric MeasureTheory Filter Module TauCeti exteriorPower ConvexBody
open scoped RealInnerProductSpace Pointwise NNReal ContDiff

namespace Dar.Gibbs
open Competitor Boundary

noncomputable section

variable {n k : ℕ}

theorem quadratic_average {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] {A : V →L[ℝ] V}
    (hp : A.IsPositive) {v : ℝ → V} (hi : IntegrableOn v (Icc (1:ℝ) 2))
    {g : ℝ → ℝ} (hg : IntegrableOn g (Icc (1:ℝ) 2))
    (hb : ∀ t ∈ Icc (1:ℝ) 2, ⟪A (v t),v t⟫ ≤ g t) :
    let w := ∫ t in Icc (1:ℝ) 2, v t
    ⟪A w,w⟫ ≤ ∫ t in Icc (1:ℝ) 2, g t := by
  intro w
  let f := fun t => 2 * ⟪A w,v t⟫ - ⟪A w,w⟫
  have ha := (hi.const_inner (𝕜:=ℝ) (A w)).const_mul (2:ℝ)
  have hc : IntegrableOn (fun _ => ⟪A w,w⟫) (Icc (1:ℝ) 2) := integrable_const _
  have he : (∫ t in Icc (1:ℝ) 2, f t) = ⟪A w,w⟫ := by
    unfold f
    rw [integral_sub ha hc,integral_const_mul,integral_inner hi,setIntegral_const,
      Real.volume_real_Icc_of_le (by norm_num),smul_eq_mul]
    unfold w
    ring
  refine he.symm.trans_le (integral_mono_ae (ha.sub hc) hg ?_)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have hq := hp.inner_nonneg_left (v t - w)
  have hs : ⟪A (v t),w⟫ = ⟪A w,v t⟫ :=
    (hp.isSymmetric _ _).trans (real_inner_comm _ _)
  rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right,hs] at hq
  change 2 * ⟪A w,v t⟫ - ⟪A w,w⟫ ≤ g t
  linarith only [hq,hb t ht]

end
end Dar.Gibbs
