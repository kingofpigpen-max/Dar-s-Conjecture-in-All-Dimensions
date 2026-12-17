module

public import Dar.EllipsoidArea
public import Mathlib.LinearAlgebra.Vandermonde

@[expose] public section

/-!
# Continuity of the mixed area coefficients

Evaluation at the integers from zero to n determines the coefficients.
This gives a continuous extension in both arguments, including to
ellipsoids of lower dimension.
-/

open MeasureTheory Metric Set ConvexBody Filter Topology
open scoped RealInnerProductSpace Pointwise

namespace Dar.Boundary.Ellipsoid
open Competitor ContinuousLinearMap

variable {n : ℕ} {T : E n →L[ℝ] E n} {u : U n} {x y : E n}


variable [NeZero n] {K Y : ConvexBody (E n)} {s : ℝ}

/-- Interpolation from the first n+1 nonnegative integer values. -/
noncomputable def interpolate (n : ℕ) (g : ℝ → ℝ) (k : Fin (n+1)) : ℝ :=
  ∑ i : Fin (n+1), (Matrix.vandermonde (fun j : Fin (n+1) => (j.val : ℝ)))⁻¹ k i * g i.val

omit [NeZero n] in
theorem interpolate_eq (a : ℕ → ℝ) (g : ℝ → ℝ)
    (h : ∀ t : ℝ, 0 ≤ t → g t = ∑ k ∈ Finset.range (n+1), t^k * a k)
    (k : Fin (n+1)) : interpolate n g k = a k.val := by
  let V := Matrix.vandermonde (fun j : Fin (n+1) => (j.val : ℝ))
  have hd : V.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr
    fun _ _ e => Fin.ext (Nat.cast_injective e)
  have he : (fun i : Fin (n+1) => g (i.val : ℝ)) =
      V.mulVec (fun i : Fin (n+1) => a i.val) := by
    ext i
    rw [h _ (Nat.cast_nonneg _),← Fin.sum_univ_eq_sum_range]
    simp only [V, Matrix.mulVec, dotProduct, Matrix.vandermonde_apply]
  change V⁻¹.mulVec (fun i : Fin (n+1) => g (i.val : ℝ)) k = _
  rw [he,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul V (isUnit_iff_ne_zero.mpr hd),
    Matrix.one_mulVec]

noncomputable def mixed (K Z : ConvexBody (E n)) (f : U n → ℝ) (k : Fin (n+1)) : ℝ :=
  interpolate n (fun t => ∫ u, f u ∂areaMeasure (n-1) (K+t • Z)) k

omit [NeZero n] in
theorem continuous_mixed {f : U n → ℝ} (hf : Continuous f) (k : Fin (n+1)) :
    Continuous (fun p : ConvexBody (E n) × ConvexBody (E n) => mixed p.1 p.2 f k) := by
  unfold mixed interpolate
  apply continuous_finsetSum
  intro i _
  apply continuous_const.mul
  exact (continuous_integral_areaMeasure (n-1) ⟨f,hf⟩).comp
    (continuous_fst.add (continuous_snd.const_smul (i.val : ℝ)))

theorem mixed_eq_coefficient (hn : 2 ≤ n) (hi : (0 : E n) ∈ interior (K : Set (E n)))
    (hs : 0 < s) (he : K = Y+s • unitBall n) (h : Function.Injective T)
    {f : U n → ℝ} (hf : Continuous f) (k : Fin (n+1)) :
    mixed K (body T) f k = coefficient T K Y f k.val :=
  interpolate_eq (coefficient T K Y f) _ (fun _ ht => polynomial hn hi hs he h ht hf) k

theorem tendsto_coefficient (hn : 2 ≤ n) (hi : (0 : E n) ∈ interior (K : Set (E n)))
    (hs : 0 < s) (he : K = Y+s • unitBall n) (h : Function.Injective T)
    {f : U n → ℝ} (hf : Continuous f) (k : ℕ) (hk : k ≤ n)
    {ι : Type*} {l : Filter ι} {M : ι → ConvexBody (E n)} (hm : Tendsto M l (𝓝 Y)) :
    Tendsto (fun i => coefficient T (M i + s • unitBall n) (M i) f k) l
      (𝓝 (coefficient T K Y f k)) := by
  let j : Fin (n+1) := ⟨k,by omega⟩
  have hK : Tendsto (fun i => M i + s • unitBall n) l (𝓝 K) := he.symm ▸ hm.add tendsto_const_nhds
  rw [← show mixed K (body T) f j = coefficient T K Y f k from
    mixed_eq_coefficient hn hi hs he h hf j]
  refine (((continuous_mixed hf j).tendsto (K,body T)).comp
    (hK.prodMk_nhds tendsto_const_nhds)).congr' ?_
  filter_upwards [Convex.eventually_isOriginConvexBody_of_tendsto hK hi] with i hi'
  exact mixed_eq_coefficient hn hi'.zero_mem_interior hs rfl h hf j

end Dar.Boundary.Ellipsoid
