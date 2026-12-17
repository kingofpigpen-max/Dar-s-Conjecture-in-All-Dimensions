module

public import Dar.PlaneDefect
public import Dar.CouplingExtension

@[expose] public section

/-!
# Reconstruction of a support function

Subadditivity on every plane makes the difference of support
functions sublinear. Extend the supporting functional on each line
with the same majorant. The resulting vectors belong to a single
compact convex body and attain the required support in every direction.
-/

open MeasureTheory Metric Set ConvexBody Convex
open scoped RealInnerProductSpace Pointwise ENNReal

namespace Dar.Boundary.Ellipsoid
open Competitor

variable {k : ℕ} {a : ℝ} {K Z : ConvexBody (E (k+2))}

private theorem minorant {n : ℕ} (p : E n → ℝ) (h0 : p 0 = 0)
    (hc : ∀ c : ℝ, 0 < c → ∀ x, p (c • x) = c * p x)
    (ha : ∀ x y, p (x+y) ≤ p x + p y) (x : E n) :
    ∃ z : E n, ⟪z,x⟫ = p x ∧ ∀ y, ⟪z,y⟫ ≤ p y := by
  let B := LinearMap.toSpanSingleton ℝ (E n) x
  let b := LinearMap.toSpanSingleton ℝ ℝ (p x)
  have hb (c : ℝ) : b c ≤ p (B c) := by
    change c * p x ≤ p (c • x)
    rcases lt_trichotomy c 0 with h|rfl|h
    · have he := ha x (-x)
      rw [add_neg_cancel,h0] at he
      rw [show c • x = (-c) • (-x) by simp,hc (-c) (neg_pos.mpr h)]
      nlinarith only [mul_nonpos_of_nonpos_of_nonneg h.le he]
    · simp [h0]
    · exact (hc c h x).ge
  obtain ⟨g,hg,hg'⟩ := Coupling.graph B b p h0 hc ha hb
  let z := (InnerProductSpace.toDual ℝ (E n)).symm g.toContinuousLinearMap
  have he (y : E n) : ⟪z,y⟫ = g y := InnerProductSpace.toDual_symm_apply
  refine ⟨z,?_,fun y => (he y).trans_le (hg' y)⟩
  rw [he]
  simpa [B,b] using hg 1

theorem TestOrder.summand (h : TestOrder a Z K) (ha : 0 < a)
    (hi : (0 : E (k+2)) ∈ interior (K : Set (E (k+2)))) :
    ∃ Y : ConvexBody (E (k+2)), K = Y+(a/2) • Z := by
  let p := fun x => K.innerSupportFun x - a/2 * Z.innerSupportFun x
  have hc (c : ℝ) (hc : 0 < c) (x) : p (c • x) = c * p x := by
    unfold p
    rw [innerSupportFun_smul_of_nonneg _ _ hc.le,innerSupportFun_smul_of_nonneg _ _ hc.le]
    ring
  have hm := minorant p (by simp [p]) hc (h.defect ha hi)
  let f := fun u : U (k+2) => p u.val
  have hcont : Continuous f := (continuous_innerSupportFun_sphere K).sub
    (continuous_const.mul (continuous_innerSupportFun_sphere Z))
  obtain ⟨x,_,hx⟩ := hm 0
  let Y : ConvexBody (E (k+2)) := ⟨wulffShape f,convex_wulffShape f,isCompact_wulffShape hcont,
    ⟨x,mem_wulffShape_iff.mpr fun u => hx u.val⟩⟩
  have he (u : U (k+2)) : (Y+(a/2) • Z).innerSupportFun u.val = K.innerSupportFun u.val := by
    have hy : Y.innerSupportFun u.val = p u.val := by
      obtain ⟨z,hz,hz'⟩ := hm u.val
      have hzY : z ∈ Y := mem_wulffShape_iff.mpr fun v => hz' v.val
      exact le_antisymm (innerSupportFun_le_iff.mpr fun _ h' => mem_wulffShape_iff.mp h' u)
        (hz.symm.trans_le (Y.inner_le_innerSupportFun _ hzY))
    rw [innerSupportFun_add,innerSupportFun_smul (half_pos ha).le,hy]
    exact sub_add_cancel _ _
  exact ⟨Y,le_antisymm (le_iff_forall_innerSupportFun_sphere_le.mpr fun u => (he u).ge)
    (le_iff_forall_innerSupportFun_sphere_le.mpr fun u => (he u).le)⟩

end Dar.Boundary.Ellipsoid
