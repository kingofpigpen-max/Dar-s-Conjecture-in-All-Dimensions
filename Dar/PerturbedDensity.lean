module

public import Dar.PerturbedScalar

@[expose] public section

/-!
# Density inequalities at a perturbed minimum

Write all measures with respect to a common finite reference measure.
The extra ball in the enlarged sum can only increase the surface area
measure. Deleting its contribution and the two penalty terms from the
right sides of the variation identities yields the two inequalities.
-/

open MeasureTheory Set Filter Topology ConvexBody
open scoped Pointwise ENNReal

namespace Dar.Perturbed
open Competitor

variable {n j : ℕ} {ε w : ℝ}

noncomputable def surface (K : ConvexBody (E n)) := areaMeasure (n-1) K

instance finite_surface (K : ConvexBody (E n)) : IsFiniteMeasure (surface K) := by
  unfold surface
  infer_instance

theorem surface_eq {K : ConvexBody (E n)} (hn : 0 < n)
    (hK : 0 ∈ interior (K : Set (E n))) : surface K = area K :=
  (Convex.lpSurfaceAreaMeasure_one_eq_areaMeasure hn K hK).symm

noncomputable def dens (M W : Measure (U n)) (u : U n) := (M.rnDeriv W u).toReal

theorem dens_add (M N W : Measure (U n)) [IsFiniteMeasure M]
    [IsFiniteMeasure N] [IsFiniteMeasure W] :
    ∀ᵐ u ∂W, dens (M+N) W u = dens M W u + dens N W u := by
  filter_upwards [Measure.rnDeriv_add' M N W, Measure.rnDeriv_lt_top M W,
    Measure.rnDeriv_lt_top N W] with u hu ha hb
  simp only [dens,hu,Pi.add_apply,ENNReal.toReal_add ha.ne hb.ne]

theorem dens_smul (M W : Measure (U n)) [IsFiniteMeasure M]
    [IsFiniteMeasure W] {a : ℝ} (ha : 0 ≤ a) :
    ∀ᵐ u ∂W, dens (ENNReal.ofReal a • M) W u = a * dens M W u := by
  filter_upwards [Measure.rnDeriv_smul_left_of_ne_top' M W
    (ENNReal.ofReal_ne_top (r := a))] with u hu
  simp only [dens,hu,Pi.smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal ha]

theorem dens_mono {M N : Measure (U n)} (W : Measure (U n))
    [IsFiniteMeasure M] [IsFiniteMeasure N] [IsFiniteMeasure W] (h : M ≤ N) :
    ∀ᵐ u ∂W, dens M W u ≤ dens N W u := by
  have : IsFiniteMeasure (N-M) := isFiniteMeasure_of_le N Measure.sub_le
  filter_upwards [dens_add (N-M) M W] with u hu
  rw [Measure.sub_add_cancel_of_le h] at hu
  rw [hu]
  exact le_add_of_nonneg_left ENNReal.toReal_nonneg

theorem add_inside {K L : ConvexBody (E n)}
    (hk : 0 ∈ interior (K : Set (E n))) (hl : 0 ∈ interior (L : Set (E n))) :
    0 ∈ interior (↑(K+L) : Set (E n)) := by
  rw [coe_add]
  exact (interior_maximal (add_subset_add interior_subset interior_subset)
    isOpen_interior.add_right) ⟨0,hk,0,hl,zero_add _⟩

theorem surface_root {K L : ConvexBody (E (j+1))} (hj : 1 ≤ j)
    (hk : 0 ∈ interior (K : Set (E (j+1)))) (hl : 0 ∈ interior (L : Set (E (j+1))))
    (W : Measure (U (j+1))) [IsFiniteMeasure W]
    (hx : surface K ≪ W) (hy : surface L ≪ W) (ht : surface (K+L) ≪ W) :
    ∀ᵐ u ∂W, (dens (surface K) W u ^ (j:ℝ)⁻¹ + dens (surface L) W u ^ (j:ℝ)⁻¹)^j ≤
      dens (surface (K+L)) W u := by
  simp only [surface_eq (Nat.succ_pos j) hk,surface_eq (Nat.succ_pos j) hl,
    surface_eq (Nat.succ_pos j) (add_inside hk hl)] at hx hy ht ⊢
  exact surface_density hj hk hl W hx hy ht

theorem surface_add {K L : ConvexBody (E (j+1))} (hj : 1 ≤ j)
    (hk : 0 ∈ interior (K : Set (E (j+1)))) (hl : 0 ∈ interior (L : Set (E (j+1)))) :
    surface K ≤ surface (K+L) := by
  let W := surface K + surface L + surface (K+L)
  have : IsFiniteMeasure W := by unfold W; infer_instance
  have hs : surface K + surface L ≤ W := Measure.le_add_right le_rfl
  have hx : surface K ≪ W := Measure.absolutelyContinuous_of_le ((Measure.le_add_right le_rfl).trans hs)
  have hy : surface L ≪ W := Measure.absolutelyContinuous_of_le ((Measure.le_add_left le_rfl).trans hs)
  have ht : surface (K+L) ≪ W := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  suffices surface K ≤ ENNReal.ofReal 1 • surface (K+L) by simpa
  apply density_to_measure hx ht zero_le_one
  filter_upwards [surface_root hj hk hl W hx hy ht] with u hu
  rw [one_mul]
  have hi : 0 ≤ dens (surface K) W u := ENNReal.toReal_nonneg
  have hi' : 0 ≤ dens (surface L) W u := ENNReal.toReal_nonneg
  apply le_trans _ hu
  calc
    _ = (dens (surface K) W u ^ (j:ℝ)⁻¹)^j :=
      (Real.rpow_inv_natCast_pow hi (by omega : j ≠ 0)).symm
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right (by positivity)) j

theorem surface_Z {D : ConvexBody (E (j+1))} (hj : 1 ≤ j)
    (hd : 0 ∈ interior (D : Set (E (j+1)))) (ε : ℝ) : surface D ≤ surface (Z ε D) := by
  have hh : 0 ≤ σ ε D := mul_nonneg (sq_nonneg _) (width_nonneg D)
  rcases hh.eq_or_lt with he|he
  · have hz : Z ε D = D := by
      apply ConvexBody.ext
      rw [Z,← he,coe_add,coe_smul,zero_smul_set (unitBall _).nonempty,add_zero]
    rw [hz]
  apply surface_add hj hd
  rw [coe_smul, interior_smul₀ he.ne']
  have hi : (0 : E (j+1)) ∈ interior (unitBall (j+1) : Set (E (j+1))) :=
    zero_mem_interior_unitBall _
  exact ⟨0,hi,smul_zero _⟩

end Dar.Perturbed
