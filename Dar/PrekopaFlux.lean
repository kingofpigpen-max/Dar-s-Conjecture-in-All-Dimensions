module

public import Dar.PrekopaSegment

@[expose] public section

/-!
# The one-dimensional integration estimate

Fix a family of vectors in the parameter directions. The terms in
the block curvature condition involving these vectors contract to
one vector V and one scalar H. For a solution of (gu)' = gw − V,
the derivative of the boundary expression is bounded above by
⟪gw,w⟫ − H. The unused difference includes ⟪gu',u'⟫.
-/

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace

namespace Dar.Prekopa

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def Definite (A : E →L[ℝ] E) : Prop := ∀ x : E, x ≠ 0 → 0 < ⟪A x,x⟫

structure Along (g g' g'' : ℝ → E →L[ℝ] E) (V V' : ℝ → E) (H : ℝ → ℝ)
    (y : ℝ) : Prop where
  positive : (g y).IsPositive
  definite : Definite (g y)
  symm : (g' y).toLinearMap.IsSymmetric
  first : HasDerivAt g (g' y) y
  second : HasDerivAt g' (g'' y) y
  mixed : HasDerivAt V (V' y) y
  curvature : ∀ u z, g y z = V y + g' y u →
    H y + 2*⟪V' y,u⟫ + ⟪g'' y u,u⟫ ≤ ⟪g y z,z⟫

variable {g g' g'' : ℝ → E →L[ℝ] E} {V V' : ℝ → E} {H : ℝ → ℝ} {y : ℝ}

noncomputable def flux (g' : ℝ → E →L[ℝ] E) (V u : ℝ → E) (y : ℝ) :=
  2*⟪V y,u y⟫ + ⟪g' y (u y),u y⟫

theorem Along.flux_deriv (h : Along g g' g'' V V' H y) {u : ℝ → E} {v : E}
    (hu : HasDerivAt u v y) :
    HasDerivAt (flux g' V u)
      (2*(⟪V y,v⟫ + ⟪V' y,u y⟫) + 2*⟪g' y (u y),v⟫ + ⟪g'' y (u y),u y⟫) y := by
  have he : ⟪g' y v,u y⟫ = ⟪g' y (u y),v⟫ :=
    (h.symm _ _).trans (real_inner_comm _ _)
  have hf := ((h.mixed.inner ℝ hu).const_mul 2).add ((h.second.clm_apply hu).inner ℝ hu)
  rw [inner_add_left,he] at hf
  unfold flux
  convert hf using 1
  ring

theorem Along.flux_bound (h : Along g g' g'' V V' H y) {u : ℝ → E} {v w : E}
    (hu : HasDerivAt u v y) (he : g' y (u y) + g y v = g y w - V y) :
    deriv (flux g' V u) y ≤ ⟪g y w,w⟫ - H y := by
  have he' : g y (w-v) = V y + g' y (u y) := by
    rw [map_sub]
    exact sub_eq_iff_eq_add.mpr (by rw [add_assoc,he]; abel)
  have hz := h.curvature (u y) (w-v) he'
  have hs : ⟪g y v,w⟫ = ⟪g y w,v⟫ :=
    (h.positive.isSymmetric _ _).trans (real_inner_comm _ _)
  rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right,hs] at hz
  have he'' := congrArg (fun x => ⟪x,v⟫) he
  simp only [inner_add_left,inner_sub_left] at he''
  rw [(h.flux_deriv hu).deriv]
  linarith only [he'',hz,h.positive.inner_nonneg_left v]

variable [FiniteDimensional ℝ E]

theorem Definite.isUnit {A : E →L[ℝ] E} (h : Definite A) : IsUnit A := by
  have hi : Function.Injective A.toLinearMap := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    by_contra hne
    have hh := h x hne
    change A x = 0 at hx
    simp [hx] at hh
  exact ContinuousLinearMap.isUnit_iff_bijective.mpr ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩

theorem Definite.inverse_apply {A : E →L[ℝ] E} (h : Definite A) (x : E) :
    A (Ring.inverse A x) = x := by
  rw [← mul_apply_eq_comp,Ring.mul_inverse_cancel A h.isUnit,
    one_apply_eq_self]

noncomputable def trial (g : ℝ → E →L[ℝ] E) (V : ℝ → E) (a : ℝ) (w : E) (s : ℝ) :=
  Ring.inverse (g s) (∫ t in a..s, (g t w - V t))

theorem trial_differentiable (h : Along g g' g'' V V' H y)
    (hg : Continuous g) (hv : Continuous V) (a : ℝ) (w : E) :
    DifferentiableAt ℝ (trial g V a w) y := by
  have hc := (hg.clm_apply (continuous_const (y := w))).sub hv
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable a y)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  exact (h.first.differentiableAt.inverse h.definite.isUnit).clm_apply hd.differentiableAt

theorem trial_bound (h : ∀ᶠ t in 𝓝 y, Along g g' g'' V V' H t)
    (hg : Continuous g) (hv : Continuous V) (a : ℝ) (w : E) :
    deriv (flux g' V (trial g V a w)) y ≤ ⟪g y w,w⟫ - H y := by
  have hc := (hg.clm_apply (continuous_const (y := w))).sub hv
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable a y)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have he : HasDerivAt (fun t => g t (trial g V a w t)) (g y w - V y) y :=
    hd.congr_of_eventuallyEq (h.mono fun t ht => ht.definite.inverse_apply _)
  have hh := h.self_of_nhds
  have hu := (trial_differentiable hh hg hv a w).hasDerivAt
  exact hh.flux_bound hu ((hh.first.clm_apply hu).unique he)

end Dar.Prekopa
