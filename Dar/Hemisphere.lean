module

public import Dar.CapDegree

@[expose] public section

/-!
# A zero of the cap moment on each transverse hemisphere

The sphere in the contact span is the equator of each hemisphere
obtained by adjoining a unit normal to that span. In the absence of
a zero, the normalized moment extends from the equator to the pole.
This would contract an odd-degree map to a constant.
-/

open MeasureTheory Set Metric ConvexBody
open scoped Topology Pointwise RealInnerProductSpace

namespace Dar.Cut
open Competitor

variable {n : ℕ} {C : ConvexBody (E n)} {S : Submodule ℝ (E n)}

private theorem extension_zero [Nontrivial S] (g : C(sphere (0 : S) 1, sphere (0 : S) 1))
    (hd : Odd g.sphereDegree)
    (m : unitInterval × sphere (0 : S) 1 → E n) (hm : Continuous m)
    (hs : ∀ z, m z ∈ S) (h₀ : ∀ u, (g u).val.val = -NormedSpace.normalize (m (0,u)))
    (h₁ : ∀ u v, m (1,u) = m (1,v)) : ∃ z, m z = 0 := by
  by_contra! hn
  let F := unitFamily m hm hn hs
  obtain ⟨x,hx⟩ := (NormedSpace.sphere_nonempty (x := (0 : S))).mpr zero_le_one
  let v : sphere (0 : S) 1 := ⟨x,hx⟩
  have hc : g.Homotopic (ContinuousMap.const (sphere (0 : S) 1) (F (1,v))) := by
    refine ⟨⟨F, ?_, ?_⟩⟩
    · intro u
      exact Subtype.ext (Subtype.ext (h₀ u).symm)
    · intro u
      apply Subtype.ext
      apply Subtype.ext
      change -NormedSpace.normalize (m (1,u)) = -NormedSpace.normalize (m (1,v))
      rw [h₁ u v]
  have hzero := hc.sphereDegree_eq.trans (ContinuousMap.sphereDegree_const _)
  obtain ⟨k,hk⟩ := hd
  omega

private noncomputable def arc (e : E n) (z : unitInterval × sphere (0 : S) 1) :=
  Real.sqrt (1 - (z.1 : ℝ)^2) • z.2.val.val + (z.1 : ℝ) • e

private theorem arc_mem (e : E n) (he : e ∈ Sᗮ) (he' : ‖e‖ = 1)
    (z : unitInterval × sphere (0 : S) 1) : arc e z ∈ U n := by
  have hu : ‖z.2.val.val‖ = 1 := mem_sphere_zero_iff_norm.mp z.2.property
  have ht : (z.1 : ℝ)^2 ≤ 1 := pow_le_one₀ z.1.property.1 z.1.property.2
  have h₀ : ⟪z.2.val.val, e⟫ = 0 := (S.mem_orthogonal e).mp he _ z.2.val.property
  have hq : ‖arc e z‖^2 = 1 := by
    rw [arc, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, h₀,
      norm_smul, norm_smul, hu, he', Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg z.1.property.1, mul_one, mul_one,
      Real.sq_sqrt (sub_nonneg.mpr ht)]
    ring
  apply mem_sphere_zero_iff_norm.mpr
  exact (sq_eq_one_iff.mp hq).resolve_right (by linarith [norm_nonneg (arc e z)])

private noncomputable def meridian (e : E n) (he : e ∈ Sᗮ) (he' : ‖e‖ = 1) :
    C(unitInterval × sphere (0 : S) 1, U n) :=
  ⟨fun z => ⟨arc e z, arc_mem e he he' z⟩, by
    apply Continuous.subtype_mk
    unfold arc
    fun_prop⟩

private theorem meridian_start (e : E n) (he : e ∈ Sᗮ) (he' : ‖e‖ = 1)
    (u : sphere (0 : S) 1) : meridian e he he' (0,u) = capDirection u := by
  apply Subtype.ext
  change arc e (0,u) = u.val.val
  simp [arc]

private theorem meridian_end (e : E n) (he : e ∈ Sᗮ) (he' : ‖e‖ = 1)
    (u v : sphere (0 : S) 1) : meridian e he he' (1,u) = meridian e he he' (1,v) := by
  apply Subtype.ext
  change arc e (1,u) = arc e (1,v)
  simp [arc]

private theorem continuous_at_fraction {T : Type*} [TopologicalSpace T]
    (f : U n × Ioo (0 : ℝ) 1 → E n) (hf : Continuous f)
    (g : C(T,U n)) (p : Ioo (0 : ℝ) 1) : Continuous (fun z => f (g z,p)) :=
  hf.comp (g.continuous.prodMk continuous_const)

variable (hC : (interior (C : Set (E n))).Nonempty)
  {μ : Measure (U n)} [IsFiniteMeasure μ] [Nontrivial S]
  (hμ : μ ≤ areaMeasure (n-1) C)
  (hs : Submodule.span ℝ (Subtype.val '' μ.support) = S)
  (hz : ∀ u : U n, u.val ∈ S → ∀ p : Ioo (0 : ℝ) 1, V hC μ u p ≠ 0)
  (hb : (∫ v : U n, v.val ∂μ) = 0)
include hμ hs hz hb

/-- If the cap moment never vanishes on the equator, every fraction
has a zero on the open hemisphere with pole e. -/
theorem hemisphere_zero_pos (e : E n) (he : e ∈ Sᗮ) (he' : ‖e‖ = 1)
    (p : Ioo (0 : ℝ) 1) :
    ∃ u : U n, V hC μ u p = 0 ∧ ∃ t ∈ Ioc (0 : ℝ) 1, u.val - t • e ∈ S := by
  let m := fun z => V hC μ (meridian e he he' z) p
  have hm : Continuous m :=
    continuous_at_fraction _ (continuous_V hC μ) (meridian e he he') p
  have hS (z) : m z ∈ S := hs.le (V_mem hC _ _ hμ)
  have h₀ (u) : (capG hC hμ hs hz p u).val.val = -NormedSpace.normalize (m (0,u)) := by
    unfold m
    rw [capG_apply, meridian_start]
  have h₁ (u v) : m (1,u) = m (1,v) := by
    unfold m
    rw [meridian_end e he he' u v]
  obtain ⟨z,hz'⟩ := extension_zero _ (capG_degree_odd hC hμ hs hz hb p) m hm hS h₀ h₁
  have hi : (meridian e he he' z).val - (z.1 : ℝ) • e ∈ S := by
    change arc e z - (z.1 : ℝ) • e ∈ S
    rw [arc, add_sub_cancel_right]
    exact S.smul_mem _ z.2.val.property
  have ht : 0 < (z.1 : ℝ) := by
    refine lt_of_le_of_ne z.1.property.1 fun h => ?_
    rw [← h, zero_smul, sub_zero] at hi
    exact hz _ hi p hz'
  exact ⟨meridian e he he' z, hz', z.1.val, ⟨ht,z.1.property.2⟩, hi⟩

theorem hemisphere_zero (e : E n) (he : e ∈ Sᗮ) (he' : ‖e‖ = 1)
    (p : Ioo (0 : ℝ) 1) :
    ∃ u : U n, V hC μ u p = 0 ∧ ∃ t ∈ Icc (0 : ℝ) 1, u.val - t • e ∈ S := by
  obtain ⟨u,hu,t,ht,h⟩ := hemisphere_zero_pos hC hμ hs hz hb e he he' p
  exact ⟨u,hu,t,⟨ht.1.le, ht.2⟩,h⟩

end Dar.Cut
