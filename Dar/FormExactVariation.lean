module

public import Dar.FormOperatorNormal

@[expose] public section

/-!
# All smooth primitives give admissible variations

Restrict the differential of a global form to the normal domain,
then apply the common cutoff. The resulting element of the period
kernel agrees on the level with the prescribed differential.
-/

open Module Metric Filter TauCeti Set MeasureTheory TopologicalSpace
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Dar.Forms.Projective.Pole

open Vanishing

noncomputable section

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {n k : ℕ} [Fact (finrank ℝ W = n+1+1)] (o : Orientation ℝ W (Fin (n+1+1)))
  {A : Opens (RadialSphere W)} {H Z : W → ℝ} {t : ℝ}

def asField (β : SmoothForm (𝓡 (n+1)) (RadialSphere W) ℝ k) : fields W n k :=
  ⟨β.val,β.isSmoothForm.of_le (by simp)⟩

theorem dMap_smooth (β : SmoothForm (𝓡 (n+1)) (RadialSphere W) ℝ k) (u : RadialSphere W) :
    dMap o u (asField β) = valueMap o u (asField (mextDerivₗ (𝓡 (n+1)) k β)) := by
  have hψ := (ψ_smooth o u 0).of_le (m := 2) (by norm_num)
  have he := mpullback_mextDeriv_at hψ ((β.isSmoothForm.of_le (m := 1)
    (by simp)).contMDiff _)
  rw [mextDeriv_eq_extDeriv] at he
  change centerD o β.val u = center o (mextDerivₗ (𝓡 (n+1)) k β).val u
  rw [mextDerivₗ_apply]
  exact he.symm

theorem projection_inclusion (a : A) {u : RadialSphere W} (hu : u ∈ A) :
    ((↑) : A → RadialSphere W) ∘ localProjection a =ᶠ[𝓝 u] id := by
  filter_upwards [A.isOpen.mem_nhds hu] with v hv
  rw [Function.comp_apply,localProjection,project_eq a v hv]
  rfl

theorem cutoff_restrict {F : W → ℝ} (hF : Defining F) (ht : 0 < t)
    (hA : ∀ u, 0 < onSphere F u → u ∈ A)
    (γ : SmoothForm (𝓡 (n+1)) (RadialSphere W) ℝ (k+1))
    (η : closedForms (𝓡 (n+1)) A (k+1))
    (he : η.val = SmoothForm.mpullback ((↑) : A → RadialSphere W) contMDiff_subtype_val γ)
    {u : RadialSphere W} (hu : t < onSphere F u) :
    (cutoff hF ht hA η).val u = γ.val u := by
  have hm := hA u (ht.trans hu)
  have ha : Nonempty A := ⟨⟨u,hm⟩⟩
  have hj := (localProjection_smooth (n := n) (Classical.choice ha) hm).mdifferentiableAt
    (by simp)
  have hi := (contMDiff_subtype_val (I := 𝓡 (n+1)) (U := A) (n := 1)).mdifferentiable
    one_ne_zero
  have hc := mpullback_comp_at hj (hi _) γ.val
  rw [(projection_inclusion (Classical.choice ha) hm).mpullback_eq (I := 𝓡 (n+1))
    (I' := 𝓡 (n+1)) γ.val,mpullback_id] at hc
  rw [(cutoff_near hF ht hA η ha hu).self_of_nhds,he,SmoothForm.coe_mpullback]
  exact hc.symm

variable [FiniteDimensional ℝ W]

theorem exact_variation (hH : Support H) (hZ : Support Z) (ht : 0 < t)
    (hA : ∀ u, 0 < onSphere (Z-H) u → u ∈ A)
    (β : SmoothForm (𝓡 (n+1)) (RadialSphere W) ℝ k) :
    ∃ d ∈ exactCutoffs (n := n) k hH hZ ht hA, HasD o (Z-H) t (asField β) d := by
  let J : A → RadialSphere W := (↑)
  have hJ : ContMDiff (𝓡 (n+1)) (𝓡 (n+1)) ∞ J := contMDiff_subtype_val
  let ξ := SmoothForm.mpullback J hJ β
  let η : closedForms (𝓡 (n+1)) A (k+1) :=
    ⟨_,mextDerivₗ_mem_closedForms (𝓡 (n+1)) k ξ⟩
  have hp : η ∈ LinearMap.ker (periodMap A n k) := by
    apply LinearMap.mem_ker.mpr
    apply (periods_eq_zero_iff (𝓡 (n+1)) A (Nat.succ_pos k) η).mpr
    rw [exactForms_succ,LinearMap.mem_range]
    exact ⟨ξ,rfl⟩
  refine ⟨_,⟨η,hp,rfl⟩,fun u hu => ?_⟩
  let γ := mextDerivₗ (𝓡 (n+1)) k β
  have he : η.val = SmoothForm.mpullback J hJ γ :=
    SmoothForm.mextDerivₗ_mpullback J hJ k β
  have hc := cutoff_restrict (hH.difference hZ) ht hA γ η he hu
  rw [dMap_smooth]
  change center o γ.val u = center o (cutoff (hH.difference hZ) ht hA η).val u
  unfold center parameterPull
  apply ContinuousAlternatingMap.ext
  intro z
  rw [mpullback_apply,mpullback_apply]
  have h' : (cutoff (hH.difference hZ) ht hA η).val (ψ o u 0) = γ.val (ψ o u 0) :=
    by rwa [ψ_zero]
  rw [h']

end

end Dar.Forms.Projective.Pole
