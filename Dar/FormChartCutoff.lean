module

public import Dar.FormFittedPull

@[expose] public section

/-!
# Cutoffs for the regularization

Choose the output cutoff equal to one near the center. At a boundary
point take the product with the reflected cutoff. At interior points
its support can be kept away from the reflecting hyperplane.
-/

open Module Metric Filter TauCeti Set
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Dar.Forms.Halfspace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e c : E} {U : Set E}

structure Cutoff (e c : E) (U : Set E) where
  θ : E → ℝ
  smooth : ContDiff ℝ ∞ θ
  compact : HasCompactSupport θ
  inside : tsupport θ ⊆ U
  plateau : θ =ᶠ[𝓝 c] 1
  even : ∀ z ∈ tsupport θ, ⟪e,z⟫ = 0 → ∀ x, θ (mirror e x) = θ x

variable [FiniteDimensional ℝ E]

private theorem bump_exists (hU : U ∈ 𝓝 c) : ∃ b : ContDiffBump c, tsupport b ⊆ U := by
  obtain ⟨r,hr,hb⟩ := nhds_basis_closedBall.mem_iff.mp hU
  let b : ContDiffBump c := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  exact ⟨b,by rw [b.tsupport_eq]; exact hb⟩

theorem cutoff_exists (e : E) (hU : U ∈ 𝓝 c) : Nonempty (Cutoff e c U) := by
  by_cases h : ⟪e,c⟫ = 0
  · obtain ⟨b,hb⟩ := bump_exists hU
    have hm : Tendsto (mirror e) (𝓝 c) (𝓝 c) :=
      by simpa only [fixed e h] using ((mirror e).continuous.tendsto c)
    refine ⟨⟨fun z => b z * b (mirror e z),
      b.contDiff.mul (b.contDiff.comp (mirror e).contDiff),
      b.hasCompactSupport.mul_right,tsupport_mul_subset_left.trans hb,?_,?_⟩⟩
    · filter_upwards [b.eventuallyEq_one,hm.eventually b.eventuallyEq_one] with z hz hz'
      change b z * b (mirror e z) = 1
      exact (congrArg₂ (· * ·) hz hz').trans (one_mul _)
    · intro z _ _ x
      rw [show mirror e (mirror e x) = x from Submodule.reflection_reflection _ _,mul_comm]
  · have hc : {z | ⟪e,z⟫ ≠ 0} ∈ 𝓝 c :=
      (isOpen_ne_fun (continuous_const.inner continuous_id) continuous_const).mem_nhds h
    obtain ⟨b,hb⟩ := bump_exists (inter_mem hU hc)
    exact ⟨⟨b,b.contDiff,b.hasCompactSupport,hb.trans inter_subset_left,b.eventuallyEq_one,
      fun z hz he => False.elim ((hb hz).2 he)⟩⟩

namespace Cutoff

variable (C : Cutoff e c U) {k : ℕ} (α : E → Form E k)

omit [FiniteDimensional ℝ E] in
theorem supported : tsupport (C.θ • α) ⊆ U := (tsupport_smul_subset_left _ _).trans C.inside

omit [FiniteDimensional ℝ E] in
theorem invariant (hi : pull (reflectionMap e) α = α)
    (z : E) (_ : z ∈ U) (hz : ⟪e,z⟫ = 0) (hs : z ∈ tsupport (C.θ • α)) :
    pull (reflectionMap e) (C.θ • α) = C.θ • α := by
  have he := C.even z (tsupport_smul_subset_left _ _ hs) hz
  funext x
  have hx := congrFun hi x
  change (C.θ (mirror e x) • α (reflectionMap e x)).compContinuousLinearMap
    (reflectionMap e) = C.θ x • α x
  rw [he]
  exact congrArg (C.θ x • ·) hx

end Cutoff

end

end Dar.Forms.Halfspace
