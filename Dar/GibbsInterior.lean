module

public import Dar.GibbsRange

@[expose] public section

/-!
# A common compact set for the deformation and its endpoints

The gradient need not be injective. All neighborhoods in the domain
are obtained by taking inverse images of sets of slopes.
-/

open Set ConvexBody TopologicalSpace Module MeasureTheory TauCeti Filter Metric exteriorPower
open scoped RealInnerProductSpace Pointwise NNReal Manifold Topology

namespace Dar.Boundary.Smoothing
open Competitor Vanishing Gibbs

noncomputable section

variable {n k : ℕ} [NeZero n] {K Y : ConvexBody (E n)} {x : E n}
  {r s t : ℝ} {Γ v : E n → E n} {M : ℝ≥0}
variable {J : Set (U n)} {A D : Opens (U n)} {W : Set (E n)}

variable (hi : (0:E n) ∈ interior (K : Set (E n))) (hs : 0 < s)
  (he : K = Y+s • unitBall n) (hx : x ∈ frontier (K : Set (E n))) (ht : 0 < t)

include hi hs he in
theorem slope_lift (hv : ∃ M, LipschitzWith M v) (hW : IsCompact W)
    (hD : ∀ y ∈ W, ∃ u ∈ D, ∃ t : ℝ, 0 < t ∧ gradient (potential K) y = t • u.val)
    (hc : ∀ z ∈ bundle K, z.1 ∈ D →
      ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 0 < a+b → a • z.1.val+b • v z.2 ∈ radialCone A) :
    ∃ r : ℝ, 0 < r ∧ (∀ y ∈ W, r < gauge (K : Set (E n)) y) ∧
      ∃ Γ : E n → E n, (∃ M, LipschitzWith M Γ) ∧
        (∀ y, r < gauge (K : Set (E n)) y → Γ y = v (Boundary.radial K y)) ∧
        ∀ y ∈ W, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 0 < a+b →
          a • gradient (potential K) y+b • Γ y ∈ radialCone A := by
  have hg (y) (hy : y ∈ W) : 0 < gauge (K : Set (E n)) y := by
    obtain ⟨u,_,t,ht,hy'⟩ := hD y hy
    exact (normal_of_gradient hi hs he ht hy').1
  obtain ⟨d,hd,hg'⟩ := hW.exists_forall_le'
    (continuous_gauge K.convex (mem_interior_iff_mem_nhds.mp hi)).continuousOn hg
  have ha (y) (hy : y ∈ W) : d/2 < gauge (K : Set (E n)) y :=
    (half_lt_self hd).trans_le (hg' y hy)
  obtain ⟨_,hv⟩ := hv
  obtain ⟨Γ,hΓ,hΓ'⟩ := ray_lift hi (half_pos hd) hv
  refine ⟨d/2,half_pos hd,ha,Γ,hΓ,hΓ',?_⟩
  intro y hy a b ha' hb hab
  obtain ⟨u,hu,t,ht,hy'⟩ := hD y hy
  rw [hΓ' y (ha y hy),hy',smul_smul]
  refine hc _ (normal_of_gradient hi hs he ht hy').2 hu _ _ (mul_nonneg ha' ht.le) hb ?_
  rcases ha'.eq_or_lt with h|h
  · simpa [← h] using hab
  exact add_pos_of_pos_of_nonneg (mul_pos h ht) hb

end
end Dar.Boundary.Smoothing
