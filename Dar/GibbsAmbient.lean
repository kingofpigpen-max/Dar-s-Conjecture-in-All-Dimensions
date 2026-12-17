module

public import Dar.GibbsData

@[expose] public section

/-!
# Energy of the ambient regularization

For any tuple, evaluate the pulled-back form on the tuple after
applying the positive square root of the source Hessian twice.
One factor belongs to the endpoint bound and the other to the
exterior norm on the right.
-/

open Set Metric MeasureTheory Filter Module TauCeti exteriorPower
open scoped RealInnerProductSpace

namespace Dar.Gibbs
open Competitor Boundary

noncomputable section

variable {n k : ℕ} {F : E n → ℝ} {h : ℝ} {J : Set (E n)}
  {α : E n → Form n k} {g : E n → ℝ}

theorem vector_integral_inner {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] {μ : Measure X} {f : X → V}
    (hi : Integrable f μ) (v : V) :
    ⟪∫ x, f x ∂μ,v⟫ = ∫ x, ⟪f x,v⟫ ∂μ := by
  rw [real_inner_comm,← integral_inner hi]
  exact integral_congr_ae (ae_of_all _ fun _ => real_inner_comm _ _)

def noiseBound (n : ℕ) : ℝ :=
  |((noiseBall_compact n).exists_bound_of_continuousOn (ζ_continuous n).continuousOn).choose|

theorem noiseBound_spec (n : ℕ) (z : E n) (hz : z ∈ noiseBall n) :
    |ζ n z| ≤ noiseBound n :=
  (Real.norm_eq_abs _).symm.trans_le
    ((((noiseBall_compact n).exists_bound_of_continuousOn
      (ζ_continuous n).continuousOn).choose_spec z hz).trans (le_abs_self _))

theorem contribution_apply (F : E n → ℝ) (h : ℝ) (α : E n → Form n k) (y z : E n)
    (w : Fin k → E n) :
    ⟪contribution F h α y z,ιMulti ℝ k w⟫ =
      ζ n z * α (flow F h z y) (tangent F h y z ∘ w) := by
  erw [contribution,real_inner_smul_left,pullVector_apply]

theorem root_blade_bound {S : E n →L[ℝ] E n} (hS : S.IsPositive)
    {L : ℝ} (hl : ‖S‖ ≤ L) (w : Fin k → E n) :
    ‖ιMulti ℝ k (root S ∘ w)‖^2 ≤ L^k * ‖ιMulti ℝ k w‖^2 := by
  have hn := (norm_nonneg _).trans hl
  have hu : ‖(root S).toLinearMap.toContinuousLinearMap‖ ≤ Real.sqrt L := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro x
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hn]
    exact root_bound hS hl x
  have he := pow_le_pow_left₀ (norm_nonneg (exteriorPower.map k (root S).toLinearMap).toContinuousLinearMap) (Wedge.norm_map_le hu k) 2
  rw [←pow_mul,Nat.mul_comm,pow_mul,Real.sq_sqrt hn] at he
  exact (blade_op_bound _ _).trans (mul_le_mul_of_nonneg_right he (sq_nonneg _))

namespace Potential

variable [NeZero n] (H : Potential F) (hh : 0 < h)
include H hh

theorem ambient_apply (ha : Measurable α) (hb : ∃ C : ℝ, ∀ x, ‖α x‖ ≤ C)
    (y : E n) (w : Fin k → E n) :
    ⟪ambient F h α y,ιMulti ℝ k w⟫ =
      ∫ z in noiseBall n, ζ n z * α (flow F h z y) (tangent F h y z ∘ w) := by
  rw [ambient,vector_integral_inner (H.contribution_integrable_z hh ha hb _)]
  exact integral_congr_ae (ae_of_all _ fun _ => contribution_apply ..)

theorem ambient_energy (ha : Controlled F α g) (y : E n) (w : Fin k → E n) :
    ⟪ambient F h α y,ιMulti ℝ k w⟫^2 ≤ noiseBound n ^ 2 * allowance F h g k y *
      ‖ιMulti ℝ k (root (fderiv ℝ (gradient F) y) ∘ w)‖^2 := by
  let S := fderiv ℝ (gradient F) y
  have hs : S.IsPositive := positive_hessian H.convex H.diff y
  have he (z : E n) :
      endpoint F h α (root S ∘ w) y z = α (flow F h z y) (tangent F h y z ∘ w) := by
    unfold endpoint tangent
    have hf : root S ∘ root S = S := by
      funext v
      exact DFunLike.congr_fun (root_sq hs) v
    rw [show fderiv ℝ (gradient F) y = S from rfl,← Function.comp_assoc (root S) (root S),hf]
    rfl
  rw [H.ambient_apply hh ha.measurable ha.bounded]
  have hx := H.endpoint_average hh (noiseBound_spec n) ha.nonneg ha.integrable
    (H.ae_flow hh y ha.energy) (root S ∘ w)
  simpa only [he,noiseBall,S] using! hx

theorem ambient_square (ha : Controlled F α g) (w : Fin k → E n) {L : ℝ}
    (hl : ∀ y, ‖fderiv ℝ (gradient F) y‖ ≤ L) :
    let f := fun y => ⟪ambient F h α y,ιMulti ℝ k w⟫^2
    let C := noiseBound n ^ 2 * (L^k * ‖ιMulti ℝ k w‖^2)
    Integrable f ∧ (∫ y, f y) ≤
      C * (2^(2*k) * windowBound n * (reverseBound n * ∫ x, g x)) := by
  let C := noiseBound n ^ 2 * (L^k * ‖ιMulti ℝ k w‖^2)
  have hp := (norm_nonneg _).trans (hl 0)
  have hc : 0 ≤ C := by unfold C; positivity
  obtain ⟨hi,he⟩ := H.allowance_integral hh k ha.measure ha.nonneg ha.integrable
  have hb (y : E n) : ⟪ambient F h α y,ιMulti ℝ k w⟫^2 ≤ C * allowance F h g k y := by
    have hy := H.allowance_nonneg hh k ha.nonneg y
    exact ((H.ambient_energy hh ha y w).trans (mul_le_mul_of_nonneg_left
      (root_blade_bound (positive_hessian H.convex H.diff y) (hl y) w)
      (mul_nonneg (sq_nonneg _) hy))).trans_eq (by unfold C; ring)
  have hme : Measurable (fun y => ⟪ambient F h α y,ιMulti ℝ k w⟫^2) :=
    (show Continuous (fun v : Blade n k => ⟪v,ιMulti ℝ k w⟫^2) from
      (continuous_id.inner continuous_const).pow 2).measurable.comp
        (H.ambient_measurable hh ha.measurable)
  have hf := (hi.const_mul C).mono_nonneg hme.aestronglyMeasurable
    (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ hb)
  refine ⟨hf,(integral_mono hf (hi.const_mul C) hb).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left he hc

end Potential
end
end Dar.Gibbs
