module

public import Dar.AnnulusFormula
public import Dar.GibbsFrame

@[expose] public section

/-!
# An upper estimate for the unweighted integral in shell coordinates
-/

open Set Metric MeasureTheory Filter Module TauCeti exteriorPower ConvexBody
open scoped RealInnerProductSpace Pointwise NNReal ContDiff

namespace Dar.Gibbs
open Competitor Boundary

noncomputable section

variable {n k : ℕ}

variable [NeZero n] {K Y : ConvexBody (E n)} {s r : ℝ}

theorem shell_integral_bound (hn : 2 ≤ n) (hi : (0:E n) ∈ interior (K : Set (E n)))
    (hs : 0 < s) (he : K = Y+s • unitBall n)
    (hr : 0 < r) (hb : ball (0:E n) r ⊆ (K:Set (E n)))
    {g : E n → ℝ} (hg : Integrable g) (hp : ∀ x, 0 ≤ g x) :
    let f := fun p : E n × ℝ => g (ψ K p.1 p.2)
    let μ := (surf K).prod (volume.restrict (Icc (1:ℝ) 2))
    Integrable f μ ∧ (∫ p, f p ∂μ) ≤ (r^(n+1))⁻¹ * ∫ x, g x := by
  intro f μ
  let := surf_finite hn (show (interior (K : Set (E n))).Nonempty from ⟨0,hi⟩)
  let P := gradientParameter hi hs he
  obtain ⟨hu,hq⟩ := P.integral (b:=2) hn hi (show (0:ℝ)<1 by norm_num) hg.integrableOn
  have hv := P.weighted_of_integrable hu
  have hae := RadialParameter.base_ae K 1 2
  have heq : (g ∘ P.push) =ᵐ[μ] f := hae.mono fun p h =>
    congrArg g (gradient_push hi hs he h.1 p.2)
  have hf : Integrable f μ := hu.congr heq
  refine ⟨hf,?_⟩
  apply (le_inv_mul_iff₀ (pow_pos hr (n+1))).mpr
  rw [← integral_const_mul]
  refine (integral_mono_ae (hf.const_mul _) hv ?_).trans ?_
  · filter_upwards [hae,heq] with p h heq
    rw [← heq,Function.comp_apply]
    apply mul_le_mul_of_nonneg_right _ (hp _)
    change _ ≤ (gradientParameter hi hs he).jac (p.1,p.2)
    rw [gradient_jac hi hs he h.1]
    exact (pow_le_pow_left₀ hr.le (frontier_support_lower hr hb h.1) _).trans
      (le_mul_of_one_le_right (pow_nonneg (hr.le.trans (frontier_support_lower hr hb h.1)) _)
        (one_le_pow₀ h.2.1))
  · change (∫ p, P.jac p * g (P.push p) ∂(surf K).prod (volume.restrict (Icc (1:ℝ) 2))) ≤ _
    rw [integral_prod _ hv,← hq]
    exact setIntegral_le_integral hg (ae_of_all _ hp)

end
end Dar.Gibbs
