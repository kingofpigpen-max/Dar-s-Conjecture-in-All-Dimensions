module

public import Dar.NormalPeriods
public import Dar.SummandOrder

@[expose] public section

/-!
# The curvature integral of a ball

Radial projection is unchanged by a positive dilation and is
idempotent. Differentiating this identity determines the action of
the exterior power of the shape operator on a pulled-back form.
-/

open TauCeti Bundle Module TopologicalSpace MeasureTheory Set Filter Metric exteriorPower
open scoped Manifold RealInnerProductSpace ContDiff Topology

namespace Dar.Vanishing

noncomputable section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {m k l : ℕ} [Fact (finrank ℝ V = m+1)] {A : Opens (RadialSphere V)}

open NormedSpace

omit [FiniteDimensional ℝ V] in
theorem normalize_differentiable {x : V} (hx : x ≠ 0) :
    DifferentiableAt ℝ NormedSpace.normalize x :=
  ((differentiableAt_id.norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul differentiableAt_id

omit [FiniteDimensional ℝ V] in
theorem project_normalize (a : A) (x : V) :
    project a (NormedSpace.normalize x) = project a x := by
  by_cases hx : x = 0
  · simp [hx]
  have he : radial a.val (NormedSpace.normalize x) = radial a.val x := by
    rw [radial,radial,dite_eq_right ((normalize_eq_zero_iff x).not.mpr hx),dite_eq_right hx]
    apply Subtype.ext
    exact normalize_eq_self_of_norm_eq_one (norm_normalize_eq_one_iff.mpr hx)
  unfold project
  rw [he]

omit [FiniteDimensional ℝ V] in
theorem pull_normalize (a : A) (η : closedForms (𝓡 m) A k)
    {u : RadialSphere V} (hu : u ∈ A) {t : ℝ} (ht : 0 < t) (z : Fin k → V) :
    t^k * pull a η u.val (fun i => fderiv ℝ NormedSpace.normalize (t • u.val) (z i)) =
      pull a η u.val z := by
  let g := fun x : V => NormedSpace.normalize (t • x)
  have hg : g u.val = u.val := by
    unfold g
    rw [normalize_smul_of_pos ht]
    exact normalize_eq_self_of_norm_eq_one (norm_eq_of_mem_sphere u)
  have hg' := normalize_differentiable (smul_ne_zero ht.ne' (ne_zero_of_mem_unit_sphere u))
  have h₁ := hg'.comp u.val (differentiableAt_id.const_smul t)
  have h₂ := (project_smooth (m := m) a hu).mdifferentiableAt (by simp)
  rw [← hg] at h₂
  have h := mpullback_comp_at (f := g) (g := project a) h₁.mdifferentiableAt h₂
    (η.val : RoughForm (𝓡 m) A ℝ k)
  have he : project a ∘ g = project a := by
    funext x
    simp [g,normalize_smul_of_pos ht,project_normalize]
  rw [he] at h
  have hv := DFunLike.congr_fun h.symm z
  erw [mpullback_apply,mfderiv_eq_fderiv] at hv
  have hf : ∀ v, fderiv ℝ g u.val v =
      t • fderiv ℝ NormedSpace.normalize (t • u.val) v := by
    intro v
    have he' := hg'.hasFDerivAt.comp u.val ((hasFDerivAt_id u.val).const_smul t)
    rw [show fderiv ℝ g u.val = _ from he'.fderiv]
    simp
  change pull a η (g u.val) (fun i => fderiv ℝ g u.val (z i)) = pull a η u.val z at hv
  simp only [hg,hf] at hv
  rw [ContinuousAlternatingMap.map_smul_univ _ (fun _ => t) (fun i => fderiv ℝ NormedSpace.normalize (t • u.val) (z i))] at hv
  simpa using hv
theorem ball_form (η : closedForms (𝓡 m) A k)
    {u : RadialSphere V} (hu : u ∈ A) {t : ℝ} (ht : 0 < t) (v : ⋀[ℝ]^k V) :
    t^k * ⟪normalVector η u,exteriorPower.map k
      (fderiv ℝ NormedSpace.normalize (t • u.val)).toLinearMap v⟫ = ⟪normalVector η u,v⟫ := by
  have hn : Nonempty A := ⟨⟨u,hu⟩⟩
  let T := exteriorPower.map k (fderiv ℝ NormedSpace.normalize (t • u.val)).toLinearMap
  let f := (innerSL ℝ (normalVector η u)).toLinearMap
  have he : (t^k) • f.comp T = f := by
    apply exteriorPower.linearMap_ext
    refine AlternatingMap.ext fun z => ?_
    change t^k * ⟪normalVector η u,T (ιMulti ℝ k z)⟫ = ⟪normalVector η u,ιMulti ℝ k z⟫
    rw [normalVector,dite_eq_left hn]
    unfold T
    rw [map_apply_ιMulti,inner_alternatingFormEquiv_symm_ιMulti,
      inner_alternatingFormEquiv_symm_ιMulti]
    exact pull_normalize (Classical.choice hn) η hu ht z
  exact LinearMap.congr_fun he v

end

end Dar.Vanishing

namespace Dar.Boundary
open Competitor Vanishing
variable {n k : ℕ} {t : ℝ} [Fact (finrank ℝ (E n) = n-1+1)] {A : Opens (U n)}

theorem gauss_zero (n : ℕ) : gauss (0 : ConvexBody (E n)) = NormedSpace.normalize := by
  funext x
  have h : nearest (0 : ConvexBody (E n)) x = 0 := nearest_mem 0 x
  rw [gauss,h,sub_zero]

theorem ball_energy (η : closedForms (𝓡 (n-1)) A k)
    {u : U n} (hu : u ∈ A) (ht : 0 < t) :
    ⟪curvature 0 k (t • u.val) (normalVector η u),normalVector η u⟫ =
      (t^k)⁻¹ * ‖normalVector η u‖^2 := by
  rw [real_inner_comm,curvature,shape,gauss_zero,eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ ht.ne')]
  exact (ball_form η hu ht (normalVector η u)).trans (real_inner_self_eq_norm_sq _)

end Dar.Boundary
