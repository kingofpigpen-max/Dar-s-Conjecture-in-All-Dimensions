module

public import Dar.FormGlue

@[expose] public section

/-!
# Local projective sections

An affine section parametrizes an open part of the manifold and
admits a local inverse there. The support functions and the form
are expressed in its coordinates. All inequalities and smoothness
requirements are imposed only on the indicated open part.
-/

open Module Filter TauCeti Bundle Set
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Dar.Forms.Projective

noncomputable section

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H]

structure Section (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (n : ℕ) where
  P : Patch I M V n
  U : Set M
  σ : M → V
  isOpen : IsOpen U
  smooth : ∀ u ∈ U, ContMDiffAt I 𝓘(ℝ, V) 2 σ u
  right : ∀ u ∈ U, P.ψ (σ u) = u
  left : ∀ u ∈ U, σ ∘ P.ψ =ᶠ[𝓝 (σ u)] id
  defining : ∀ u ∈ U, ContDiffAt ℝ 2 P.F (σ u)
  positive : ∀ u ∈ U, 0 < P.F (σ u)
  support : ∀ u ∈ U, ContDiffAt ℝ 3 P.B (σ u)
  convex : ∀ u ∈ U, ∀ v : V, v ≠ 0 → 0 < ⟪hessian P.B (σ u) v,v⟫

namespace Section

variable {M V : Type*} {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {n k : ℕ} (D J : Section I M V n) {u : M} (α : RoughForm I M ℝ (k+1))

def flatFlux : RoughForm 𝓘(ℝ, V) V ℝ n :=
  chartFlux D.P.b D.P.F D.P.B (parameterPull D.P.ψ α)

def flux : RoughForm I M ℝ n :=
  mpullback I 𝓘(ℝ, V) D.σ (D.flatFlux α)

omit [IsManifold I ∞ M] in
theorem metric_pos (hu : u ∈ D.U) (v : V) (hv : v ≠ 0) :
    0 < metric D.P.F D.P.B (D.σ u) v v := by
  rw [← tensor_inner,tensor_hessian,_root_.smul_apply,real_inner_smul_left]
  exact mul_pos (inv_pos.mpr (D.positive u hu)) (D.convex u hu v hv)

variable {α}

theorem flux_regular (hα : IsSmoothForm I 2 α) (hu : u ∈ D.U) :
    RegularAt (D.flux α) u := by
  obtain ⟨A,hA⟩ := exists_normalized ((D.support u hu).of_le (by norm_num)) (D.metric_pos hu)
  have h := chartFlux_regular D.P.b (D.defining u hu) (D.positive u hu).ne'
    (D.support u hu) (tensor_invertible (normalized_invertible hA) hA)
    (D.P.pull_contDiff hα).contDiffAt
  exact ContMDiffAt.mpullback_form («ω» := D.flatFlux α)
    (regularAt_model (φ := D.flatFlux α) h) (D.smooth u hu) (by norm_num)

omit [IsManifold I ∞ M] in
theorem right_near (hu : u ∈ D.U) : D.P.ψ ∘ D.σ =ᶠ[𝓝 u] id := by
  filter_upwards [D.isOpen.mem_nhds hu] with v hv using D.right v hv

omit [IsManifold I ∞ M] in
theorem pull_transition (hu : u ∈ J.U) (hd : u ∈ D.U)
    (γ : RoughForm I M ℝ k) :
    parameterPull D.P.ψ γ =ᶠ[𝓝 (D.σ u)] fun y =>
      (parameterPull J.P.ψ γ ((J.σ ∘ D.P.ψ) y)).compContinuousLinearMap
        (fderiv ℝ (J.σ ∘ D.P.ψ) y) := by
  have hj : J.U ∈ 𝓝 (D.P.ψ (D.σ u)) := by
    rw [D.right u hd]
    exact J.isOpen.mem_nhds hu
  filter_upwards [(D.P.smooth (D.σ u)).continuousAt.preimage_mem_nhds hj] with y hy
  have hψ := (D.P.smooth y).mdifferentiableAt (by norm_num)
  have hσ := (J.smooth _ hy).mdifferentiableAt (by norm_num)
  have he : J.P.ψ ∘ (J.σ ∘ D.P.ψ) =ᶠ[𝓝 y] D.P.ψ :=
    (J.right_near hy).comp_tendsto hψ.continuousAt
  have hb := mpullback_comp_at (hσ.comp y hψ)
    ((J.P.smooth _).mdifferentiableAt (by norm_num)) γ
  rw [he.mpullback_eq (I := 𝓘(ℝ, V)) (I' := I) γ] at hb
  unfold parameterPull
  rw [hb]
  ext z
  rw [mpullback_apply,mfderiv_eq_fderiv]
  rfl

omit [IsManifold I ∞ M] in
theorem pull_flux (α : RoughForm I M ℝ (k+1)) (hu : u ∈ D.U) :
    parameterPull D.P.ψ (D.flux α) =ᶠ[𝓝 (D.σ u)] D.flatFlux α := by
  have hj : D.U ∈ 𝓝 (D.P.ψ (D.σ u)) := by
    rw [D.right u hu]
    exact D.isOpen.mem_nhds hu
  filter_upwards [(D.P.smooth (D.σ u)).continuousAt.preimage_mem_nhds hj,
    eventually_eventually_nhds.mpr (D.left u hu)] with y hy he
  have hb := mpullback_comp_at ((D.P.smooth y).mdifferentiableAt (by norm_num))
    ((D.smooth _ hy).mdifferentiableAt (by norm_num)) (D.flatFlux α)
  change D.σ ∘ D.P.ψ =ᶠ[𝓝 y] id at he
  rw [he.mpullback_eq (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, V)) (D.flatFlux α),mpullback_id] at hb
  exact hb.symm

end Section

end

end Dar.Forms.Projective
