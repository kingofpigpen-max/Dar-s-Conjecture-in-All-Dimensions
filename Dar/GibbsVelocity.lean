module

public import Dar.GibbsAttenuate

@[expose] public section

/-!
# The exterior norm of the velocity and the spatial derivatives

The first argument is the velocity. The remaining arguments are
controlled by a single exterior power of the attenuated differential,
so the determinant from the source occurs only once.
-/

open Module exteriorPower
open scoped RealInnerProductSpace

namespace Dar.Gibbs
open Competitor

noncomputable section

variable {n k : ℕ} {A R S M D : E n →L[ℝ] E n} {t L h s C : ℝ}

def curried {U V W : Type} [NormedAddCommGroup U] [NormedAddCommGroup V]
    [NormedAddCommGroup W] [NormedSpace ℝ U] [NormedSpace ℝ V] [NormedSpace ℝ W]
    [FiniteDimensional ℝ U] [FiniteDimensional ℝ V]
    (f : U →ₗ[ℝ] V →ₗ[ℝ] W) : U →L[ℝ] V →L[ℝ] W :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp f).toContinuousLinearMap

def prepend (n k : ℕ) :=
  curried (U:=E n) (V:=↥(⋀[ℝ]^k (E n))) (W:=↥(⋀[ℝ]^(k+1) (E n)))
    (alternatingMapLinearEquiv.toLinearMap.comp (ιMulti ℝ (k+1) (M := E n)).curryLeft)

theorem prepend_apply (x : E n) (w : Fin k → E n) :
    prepend n k x (ιMulti ℝ k w) = ιMulti ℝ (k+1) (Fin.cons x w) := by
  change alternatingMapLinearEquiv ((ιMulti ℝ (k+1) (M := E n)).curryLeft x)
    (ιMulti ℝ k w) = _
  rw [alternatingMapLinearEquiv_apply_ιMulti]
  rfl

theorem blade_op_bound (B : E n →L[ℝ] E n) (w : Fin k → E n) :
    ‖ιMulti ℝ k (B ∘ w)‖^2 ≤
      ‖(exteriorPower.map k B.toLinearMap).toContinuousLinearMap‖^2 * ‖ιMulti ℝ k w‖^2 := by
  rw [← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  have e : ιMulti ℝ k (B ∘ w) = exteriorPower.map k B.toLinearMap (ιMulti ℝ k w) :=
    (map_apply_ιMulti B.toLinearMap w).symm
  rw [e]
  exact ContinuousLinearMap.le_opNorm (exteriorPower.map k B.toLinearMap).toContinuousLinearMap _

theorem prepend_bound (x : E n) (w : Fin k → E n) :
    ‖ιMulti ℝ (k+1) (Fin.cons x w)‖^2 ≤
      ‖prepend n k‖^2 * ‖x‖^2 * ‖ιMulti ℝ k w‖^2 := by
  rw [← prepend_apply,← mul_pow,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (((prepend n k x).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right ((prepend n k).le_opNorm x) (norm_nonneg _))) 2

def velocityConst (w : Fin k → E n) (L C : ℝ) :=
  2^n * ‖prepend n k‖^2 * C^2 * (1+(2*L+8))^n * L^n * ‖ιMulti ℝ k w‖^2

theorem velocityConst_nonneg (w : Fin k → E n) (hL : 1 ≤ L) (C : ℝ) :
    0 ≤ velocityConst w L C := by
  unfold velocityConst
  positivity

set_option maxHeartbeats 1200000 in
theorem velocity_bound (hA : A.IsPositive) (hR : R.IsPositive) (hS : S.IsPositive)
    (hL : 1 ≤ L) (hlr : ‖R‖ ≤ L) (hls : ‖S‖ ≤ L) (hh : 0 < h) (ht : h ≤ t)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (hm : ‖M‖ ≤ 2)
    (hd : ∀ x, D x = (1-s) • x + t⁻¹ • A (M (A (S x))))
    {v : E n} (hv : ‖v‖ ≤ C) (w : Fin k → E n) :
    ‖ιMulti ℝ (k+1) (root R ∘ Fin.cons (A v) (D ∘ w))‖^2 ≤
      velocityConst w L C * t * factor A R t * factor A S h := by
  let B := A.toLinearMap ∘ₗ (root R).toLinearMap
  let G := root (gram B t)
  let J := attenuate B t
  let D₀ := J.comp ((root R).comp D)
  let y := J (root R (A v))
  have hp := hh.trans_le ht
  have hg : ‖(exteriorPower.map (k+1) G.toLinearMap).toContinuousLinearMap‖^2 ≤
      2^n * factor A R t := by
    have hi (x : E n) : ‖G.toLinearMap x‖^2 ≤ 1 * (‖x‖^2 + t⁻¹ * ‖B x‖^2) := by
      change ‖root (gram B t) x‖^2 ≤ _
      rw [root_norm (gram_pos B hp),gram_inner,one_mul]
    have q := gram_blade hp zero_le_one hi (k+1)
    rw [one_add_one_eq_two,show LinearMap.det (gram B t).toLinearMap = _ from
      gram_factor hA hR t] at q
    exact q
  have hd₀ : ‖(exteriorPower.map k D₀.toLinearMap).toContinuousLinearMap‖^2 ≤
      (1+(2*L+8))^n * (L^n * factor A S h) := by
    exact (gram_blade (D:=D₀.toLinearMap) (B:=A.toLinearMap ∘ₗ S.toLinearMap)
      hh (L:=2*L+8) (by positivity) (attenuate_deriv hA hR hL hlr hh ht hs hs' hm hd) k).trans
        (mul_le_mul_of_nonneg_left (gram_source hA hS hh hL hls) (by positivity))
  have hy : ‖y‖^2 ≤ t * C^2 := (attenuate_axis hA hR hp v).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv 2) hp.le)
  have he : root R ∘ Fin.cons (A v) (D ∘ w) =
      G ∘ Fin.cons y (D₀ ∘ w) := by
    rw [Fin.comp_cons,Fin.comp_cons,show G y = root R (A v) from root_attenuate B hp _]
    congr 1
    exact funext fun i => (root_attenuate B hp _).symm
  rw [he]
  have hx := (blade_op_bound D₀ w).trans
    (mul_le_mul_of_nonneg_right hd₀ (sq_nonneg _))
  have hu := (prepend_bound y (D₀ ∘ w)).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left hy (sq_nonneg _)) hx (sq_nonneg _) (by positivity))
  refine ((blade_op_bound G (Fin.cons y (D₀ ∘ w))).trans
    (mul_le_mul hg hu (sq_nonneg _) ((sq_nonneg _).trans hg))).trans_eq ?_
  unfold velocityConst
  ring

end

end Dar.Gibbs
