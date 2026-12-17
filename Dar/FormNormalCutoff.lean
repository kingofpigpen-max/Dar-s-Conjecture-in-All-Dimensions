module

public import Dar.FormWeakClass
public import Dar.NormalForm

@[expose] public section

/-!
# Restriction of the spherical energy to a normal domain

A common scalar cutoff realizes every smooth closed form on an open
domain as a global twice differentiable form near a fixed positive
superlevel. The operation is linear, hence preserves affine families.
No extension across the boundary of the original domain is required.
-/

open TauCeti Module Metric Bundle Filter Set MeasureTheory TopologicalSpace
open scoped Manifold ContDiff RealInnerProductSpace Topology

namespace Dar.Forms.Projective.Pole

open Vanishing

noncomputable section

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {n k : ℕ} [Fact (finrank ℝ W = n+1+1)] {A : Opens (RadialSphere W)}
  {F : W → ℝ} {t : ℝ} (hF : Defining F) (ht : 0 < t)
  (hA : ∀ u, 0 < onSphere F u → u ∈ A)

def levelCutoff (F : W → ℝ) (t : ℝ) (u : RadialSphere W) : ℝ :=
  Real.smoothTransition ((3 * onSphere F u - t) / t)

omit [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] in
include ht in
theorem levelCutoff_one {u : RadialSphere W} (hu : t ≤ onSphere F u) :
    levelCutoff F t u = 1 :=
  Real.smoothTransition.one_of_one_le ((le_div_iff₀ ht).mpr (by linarith))

def localProjection (a : A) (u : RadialSphere W) : A := project a u.val

omit [FiniteDimensional ℝ W] in
theorem localProjection_smooth (a : A) {u : RadialSphere W} (hu : u ∈ A) :
    ContMDiffAt (𝓡 (n+1)) (𝓡 (n+1)) ∞ (localProjection a) u :=
  (project_smooth (m := n+1) a hu).comp u (contMDiff_coe_sphere u)

omit [FiniteDimensional ℝ W] in
include hF ht hA in
theorem cutoff_smooth (a : A) (η : closedForms (𝓡 (n+1)) A (k+1)) :
    IsSmoothForm (𝓡 (n+1)) 2 (fun u => levelCutoff F t u •
      mpullback (𝓡 (n+1)) (𝓡 (n+1)) (localProjection a)
        (η.val : RoughForm (𝓡 (n+1)) A ℝ (k+1)) u) := by
  have hf := hF.onSphere_smooth (n := n)
  have hθ : ContMDiff (𝓡 (n+1)) 𝓘(ℝ, ℝ) 2 (levelCutoff F t) :=
    ((Real.smoothTransition.contDiff (n := 2)).comp
      (show ContDiff ℝ 2 (fun y : ℝ => (3 * y - t) / t) by fun_prop)).comp_contMDiff hf
  have hs : tsupport (levelCutoff F t) ⊆ (A : Set (RadialSphere W)) := by
    refine (closure_minimal (s := Function.support (levelCutoff F t))
      (t := {u | t/3 ≤ onSphere F u}) ?_
      (isClosed_le continuous_const hf.continuous)).trans ?_
    · rw [Function.support_subset_iff']
      intro u hu
      change ¬ t/3 ≤ onSphere F u at hu
      exact Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) ht.le)
    · exact fun u hu => hA u (lt_of_lt_of_le (div_pos ht (by norm_num : (0 : ℝ) < 3)) hu)
  rw [isSmoothForm_def]
  refine hθ.contMDiffOn.smul_section_of_tsupport A.isOpen hs fun u hu => ?_
  have h := ContMDiffAt.mpullback_form
    («ω» := (η.val : RoughForm (𝓡 (n+1)) A ℝ (k+1)))
    (η.val.contMDiff _) (localProjection_smooth (n := n) a hu) (by simp)
  exact (h.of_le (by simp)).contMDiffWithinAt

def cutoffAt (hF : Defining F) (ht : 0 < t) (hA : ∀ u, 0 < onSphere F u → u ∈ A)
    (a : A) : closedForms (𝓡 (n+1)) A (k+1) →ₗ[ℝ] sections W n k where
  toFun η := ⟨_, cutoff_smooth hF ht hA a η⟩
  map_add' η ξ := by
    apply Subtype.ext
    funext u
    change levelCutoff F t u • mpullback (𝓡 (n+1)) (𝓡 (n+1)) (localProjection a)
      ((η.val : RoughForm (𝓡 (n+1)) A ℝ (k+1)) + (ξ.val : RoughForm (𝓡 (n+1)) A ℝ (k+1))) u = _
    rw [mpullback_add,Pi.add_apply,smul_add]
    rfl
  map_smul' c η := by
    apply Subtype.ext
    funext u
    change levelCutoff F t u • mpullback (𝓡 (n+1)) (𝓡 (n+1)) (localProjection a)
      (c • (η.val : RoughForm (𝓡 (n+1)) A ℝ (k+1))) u = _
    rw [mpullback_smul,Pi.smul_apply,smul_comm]
    rfl

open Classical in
def cutoff (hF : Defining F) (ht : 0 < t) (hA : ∀ u, 0 < onSphere F u → u ∈ A) :
    closedForms (𝓡 (n+1)) A (k+1) →ₗ[ℝ] sections W n k :=
  if ha : Nonempty A then cutoffAt hF ht hA (Classical.choice ha) else 0

variable (o : Orientation ℝ W (Fin (n+1+1))) {u : RadialSphere W}

omit [FiniteDimensional ℝ W] in
theorem localProjection_comp (a : A) (u : RadialSphere W) :
    localProjection a ∘ ψ o u = project a ∘ lift o u := by
  funext x
  have he : Vanishing.radial a.val (lift o u x) = ψ o u x := by
    rw [Vanishing.radial,dite_eq_right (lift_ne o u x)]
    rfl
  unfold Function.comp localProjection project
  rw [radial_self,he]

theorem read_cutoffAt (a : A) (η : closedForms (𝓡 (n+1)) A (k+1))
    (hu : t ≤ onSphere F u) :
    readLinear o u (cutoffAt hF ht hA a η) =
      (Vanishing.pull a η u.val).compContinuousLinearMap (horizontal o u) := by
  have hm := hA u (ht.trans_le hu)
  have hj : MDifferentiableAt (𝓡 (n+1)) (𝓡 (n+1)) (localProjection a) (ψ o u 0) := by
    rw [ψ_zero]
    exact (localProjection_smooth a hm).mdifferentiableAt (by simp)
  have h0 : lift o u 0 = u.val := by simp [lift]
  have hp : MDifferentiableAt 𝓘(ℝ, W) (𝓡 (n+1)) (project a) (lift o u 0) := by
    rw [h0]
    exact (project_smooth a hm).mdifferentiableAt (by simp)
  let ξ := (η.val : RoughForm (𝓡 (n+1)) A ℝ (k+1))
  have he := mpullback_comp_at ((ψ_smooth o u 0).mdifferentiableAt (by norm_num)) hj ξ
  rw [localProjection_comp,mpullback_comp_at
    ((lift_smooth o u).contMDiff.contMDiffAt.mdifferentiableAt (by simp)) hp] at he
  change mpullback 𝓘(ℝ, Plane n) (𝓡 (n+1)) (ψ o u) (cutoffAt hF ht hA a η).val 0 = _
  refine Eq.trans ?_ (Eq.trans he.symm ?_)
  · apply ContinuousAlternatingMap.ext
    intro v
    rw [mpullback_apply,mpullback_apply]
    have hc : (cutoffAt hF ht hA a η).val (ψ o u 0) =
        mpullback (𝓡 (n+1)) (𝓡 (n+1)) (localProjection a) ξ (ψ o u 0) := by
      rw [ψ_zero]
      change levelCutoff F t u • _ = _
      rw [levelCutoff_one ht hu,one_smul]
    rw [hc]
  · apply ContinuousAlternatingMap.ext
    intro v
    rw [mpullback_apply,mfderiv_eq_fderiv,lift_derivative,h0]
    rfl

theorem read_cutoff (η : closedForms (𝓡 (n+1)) A (k+1)) (hu : t ≤ onSphere F u) :
    readLinear o u (cutoff hF ht hA η) =
      (alternatingFormEquiv W (k+1) (normalVector η u)).compContinuousLinearMap
        (horizontal o u) := by
  have ha : Nonempty A := ⟨⟨u,hA u (ht.trans_le hu)⟩⟩
  rw [cutoff,dite_eq_left ha,normalVector,dite_eq_left ha,LinearEquiv.apply_symm_apply]
  exact read_cutoffAt hF ht hA o _ _ hu

end

end Dar.Forms.Projective.Pole
