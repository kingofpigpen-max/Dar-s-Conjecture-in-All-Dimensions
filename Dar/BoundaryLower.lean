module

public import Dar.BoundarySum
public import Dar.BoundaryDerivative
public import Dar.BoundaryScalar
public import Dar.PerturbedArea

@[expose] public section

/-!
# The boundary inequality from a bound on the overlap

For each positive r decrease the test on the sum by r and use an
overlap rate smaller than the limiting rate by r. After taking the
first variation, let r tend to zero.
-/

open MeasureTheory Set ConvexBody Filter Topology
open scoped Pointwise

namespace Dar.Boundary
open Competitor Perturbed

variable {n : ℕ} {K₀ L₀ K L : ConvexBody (E n)} {F G H : U n × E n → ℝ}
  {w ε q r R : ℝ} {τ : ℕ → ℝ}

private theorem fixed_penalty {X Y : ConvexBody (E n)}
    (hε : 0 ≤ ε) (hX : X ≤ K) (hY : Y ≤ L) (m : ℝ) :
    denominator w ε (v X * v Y) m (linear K₀ L₀ K L) ≤ T w ε K₀ L₀ X Y m := by
  have h : 0 ≤ weight K₀ L₀ := Real.sqrt_nonneg _
  rw [T_eq]
  unfold denominator
  apply sub_le_sub le_rfl
  apply mul_le_mul_of_nonneg_left _ hε
  apply sub_le_sub _ le_rfl
  exact add_le_add
    (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (mixedQuermassintegral_mono 0 le_rfl hX)
        (pow_nonneg (v_nonneg K₀) _)) h)
    (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (mixedQuermassintegral_mono 0 le_rfl hY)
        (pow_nonneg (v_nonneg L₀) _)) (inv_nonneg.mpr h))

variable [NeZero n]

private theorem fixed_test (hn : 2 ≤ n) (hw : 1/2 < w) (hw' : w < 1) (hε : 0 ≤ ε)
    (hmin : Minimizer w ε K₀ L₀ K L)
    (hK : (0 : E n) ∈ interior (K : Set (E n)))
    (hL : (0 : E n) ∈ interior (L : Set (E n))) (hF : Test F) (hG : Test G)
    (hH : Test H) (hle : ∀ (u : U n) (x y : E n), H (u,x+y) ≤ F (u,x) + G (u,y))
    (hr : 0 < r) (hτ : ∀ i, 0 < τ i) (ht : Tendsto τ atTop (𝓝 0))
    (hmax : ∀ᶠ i in atTop, ∀ z : E n,
      volume.real ((vary K F (τ i) : Set (E n)) ∩ (z +ᵥ (vary L G (τ i) : Set (E n)))) ≤
        (1-τ i*q)^n) :
    ratio w ε K₀ L₀ K L * (∫ z, trim H (σ ε (K+L)) r z ∂joint (Z ε (K+L))) +
      (2*w-1)*(v K*v L)^w*(n*q) ≤
      prefactor w ε K L / volume.real (K : Set (E n)) * (∫ z, F z ∂joint K) +
      prefactor w ε K L / volume.real (L : Set (E n)) * (∫ z, G z ∂joint L) := by
  have hn' : 0 < n := by omega
  have hZ := interior_Z_sum hK hL ε
  have hpos (X : ConvexBody (E n)) (hx : (0 : E n) ∈ interior (X : Set (E n))) :
      0 < volume.real (X : Set (E n)) :=
    (pow_pos (v_pos ⟨0,hx⟩) _).trans_eq (v_pow hn' X)
  refine scalar_lower hn' (hpos _ hK) (hpos _ hL) (hpos _ hZ)
    ?_ ?_ ?_ (hasDeriv_vary hn hK hF) (hasDeriv_vary hn hL hG)
    (hasDeriv_vary hn hZ (hH.trim _ _)) (x := v K*v L) rfl
    (T_eq w ε K₀ L₀ K L 1).symm hτ ht ?_
  · rw [vary_zero]
  · rw [vary_zero]
  · rw [vary_zero]
  have hτ' : Tendsto τ atTop (𝓝[≥] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall fun i => (hτ i).le⟩
  have hm : ∀ᶠ i in atTop, 0 < 1 - τ i * q :=
    ht.eventually ((show Continuous (fun t => 1 - t*q) by fun_prop).continuousAt.eventually
      (lt_mem_nhds (by simp)))
  filter_upwards [hm, hmax,
    hτ'.eventually (compare_vary_sum hn' hw hw' hmin hK hL hF hG hH hle hr)] with i hi hm hc
  have hx : vary K F (τ i) ≤ K := vary_subset K hF (hτ i).le
  have hy : vary L G (τ i) ≤ L := vary_subset L hG (hτ i).le
  exact le_trans (mul_le_mul_of_nonneg_left (fixed_penalty hε hx hy _) (v_nonneg _))
    (hc _ hi hm)

/-- The boundary inequality with the overlap term n R. It suffices
that every smaller rate bounds the maximum along a single sequence. -/
theorem boundary_lower (hn : 2 ≤ n) (hw : 1/2 < w) (hw' : w < 1) (hε : 0 ≤ ε)
    (hmin : Minimizer w ε K₀ L₀ K L)
    (hK : (0 : E n) ∈ interior (K : Set (E n)))
    (hL : (0 : E n) ∈ interior (L : Set (E n))) (hF : Test F) (hG : Test G)
    (hH : Test H) (hle : ∀ (u : U n) (x y : E n), H (u,x+y) ≤ F (u,x) + G (u,y))
    (hτ : ∀ i, 0 < τ i) (ht : Tendsto τ atTop (𝓝 0))
    (hmax : ∀ q < R, ∀ᶠ i in atTop, ∀ z : E n,
      volume.real ((vary K F (τ i) : Set (E n)) ∩ (z +ᵥ (vary L G (τ i) : Set (E n)))) ≤
        (1-τ i*q)^n) :
    ratio w ε K₀ L₀ K L * (∫ z, H (z.1,z.2 - σ ε (K+L) • z.1.val) ∂joint (Z ε (K+L))) +
      (2*w-1)*(v K*v L)^w*(n*R) ≤
      prefactor w ε K L / volume.real (K : Set (E n)) * (∫ z, F z ∂joint K) +
      prefactor w ε K L / volume.real (L : Set (E n)) * (∫ z, G z ∂joint L) := by
  have hi : (interior (Z ε (K+L) : Set (E n))).Nonempty := ⟨0,interior_Z_sum hK hL ε⟩
  have hm := (integral_trim hn hi hH (σ ε (K+L))).mono_left
    (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  have hq : Tendsto (fun r => R - r) (𝓝[>] (0 : ℝ)) (𝓝 R) := by
    simpa using ((show Continuous (fun r => R - r) by fun_prop).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  apply le_of_tendsto ((hm.const_mul (ratio w ε K₀ L₀ K L)).add
    ((hq.const_mul (n:ℝ)).const_mul ((2*w-1)*(v K*v L)^w)))
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact fixed_test hn hw hw' hε hmin hK hL hF hG hH hle hr hτ ht
    (hmax (R-r) (sub_lt_self R hr))

end Dar.Boundary
