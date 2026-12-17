module

public import Dar.GibbsNear
public import Dar.GibbsNeighborhood

@[expose] public section

/-!
# Compact control of the gradient over a normal domain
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
theorem gauge_potential : Potential (potential K) := by
  obtain ⟨c,C,hc,_,hb⟩ := potential_bounds hi
  exact ⟨potential_convex hi,potential_diff hi hs he,potential_lipschitz hi hs he,
    c,hc,fun y => (hb y).1⟩

include hi hs he in
theorem normal_of_gradient {y : E n} {u : U n} (ht : 0 < t)
    (hu : gradient (potential K) y = t • u.val) :
    0 < gauge (K : Set (E n)) y ∧ (u,Boundary.radial K y) ∈ bundle K := by
  have hy : y ≠ 0 := by
    intro h
    rw [h,gradient_potential hi hs he,coneLift,gauge_zero,zero_smul] at hu
    exact smul_ne_zero ht.ne' (ne_zero_of_mem_unit_sphere u) hu.symm
  have hf := radial_mem_frontier hi hy
  have hg := radial_gauge_pos hi hy
  have hgt := gradient_ray hi hs he hf hg
  rw [gauge_radial hi hy,hu] at hgt
  have hv := congrArg NormedSpace.normalize hgt
  rw [NormedSpace.normalize_smul_of_pos ht,NormedSpace.normalize_smul_of_pos
    (div_pos hg (normal_inner_pos hi hf)),NormedSpace.normalize_eq_self_of_norm_eq_one
      (mem_sphere_zero_iff_norm.mp u.property),
    NormedSpace.normalize_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.mp
      (normal K (Boundary.radial K y)).property)] at hv
  rw [show u = normal K (Boundary.radial K y) from Subtype.ext hv]
  exact ⟨hg,mem_bundle_iff.mpr (normal_spec ⟨0,hi⟩ hf)⟩

def slopes (J : Set (U n)) :=
  (fun p : ℝ × U n => p.1 • p.2.val) '' (Icc (1:ℝ) 2 ×ˢ J)

theorem slope_region (hJ : IsCompact J) (hj : J ⊆ D) :
    ∃ B : Set (U n), IsCompact B ∧ B ⊆ D ∧ ∃ P Q : Set (E n),
      IsCompact P ∧ IsCompact Q ∧ slopes J ⊆ interior Q ∧ Q ⊆ interior P ∧
      ∀ y ∈ P, ∃ u ∈ B, ∃ t ∈ Icc (1/2:ℝ) 3, y = t • u.val := by
  let : Fact (finrank ℝ (E n) = n-1+1) :=
    ⟨by rw [finrank_euclideanSpace,Fintype.card_fin,Nat.sub_add_cancel (NeZero.pos n)]⟩
  obtain ⟨B,hB,hB₁,hB₂⟩ := exists_compact_between hJ D.isOpen hj
  let D' : Opens (U n) := ⟨interior B,isOpen_interior⟩
  let V := radialCone D' ∩ (fun y : E n => ‖y‖) ⁻¹' Ioo (1/2:ℝ) 3
  have hV : IsOpen V := (radialCone_open (m:=n-1) D').inter (isOpen_Ioo.preimage continuous_norm)
  have hS : IsCompact (slopes J) := (isCompact_Icc.prod hJ).image (by fun_prop)
  have hl (t : ℝ) (ht : 0 < t) (u : U n) : ‖t • u.val‖ = t := by
    rw [norm_smul,mem_sphere_zero_iff_norm.mp u.property,mul_one,Real.norm_of_nonneg ht.le]
  have hi' : slopes J ⊆ V := by
    rintro _ ⟨⟨t,u⟩,⟨ht,hu⟩,rfl⟩
    change t ∈ Icc (1:ℝ) 2 at ht
    have ht' := zero_lt_one.trans_le ht.1
    refine ⟨⟨u,hB₁ hu,t,ht',rfl⟩,?_⟩
    change ‖t • u.val‖ ∈ Ioo (1/2:ℝ) 3
    rw [hl t ht' u]
    exact ⟨lt_of_lt_of_le (by norm_num) ht.1,lt_of_le_of_lt ht.2 (by norm_num)⟩
  obtain ⟨P,hP,hP₁,hP₂⟩ := exists_compact_between hS hV hi'
  obtain ⟨Q,hQ,hQ₁,hQ₂⟩ := exists_compact_between hS isOpen_interior hP₁
  refine ⟨B,hB,hB₂,P,Q,hP,hQ,hQ₁,hQ₂,?_⟩
  intro y hy
  obtain ⟨⟨u,hu,t,ht,rfl⟩,hb⟩ := hP₂ hy
  change ‖t • u.val‖ ∈ Ioo (1/2:ℝ) 3 at hb
  rw [hl t ht u] at hb
  exact ⟨u,interior_subset hu,t,Ioo_subset_Icc_self hb,rfl⟩

end
end Dar.Boundary.Smoothing
