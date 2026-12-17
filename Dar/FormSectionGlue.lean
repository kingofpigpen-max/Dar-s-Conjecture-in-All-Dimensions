module

public import Dar.FormSection

@[expose] public section

/-!
# Gluing the projective flux

Compatibility is formulated solely in terms of the change of
coordinates, its oriented Jacobian and the two homogeneous
functions. It does not require agreement of the local forms
or of their derivatives.
-/

open Module Filter TauCeti Bundle Set
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Dar.Forms.Projective.Section

noncomputable section

variable {E H M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {n k : ℕ} (D J : Section I M V n) {u : M} {α : RoughForm I M ℝ (k+1)}

def Compatible (u : M) : Prop :=
  let g := J.σ ∘ D.P.ψ
  let x := D.σ u
  D.P.b = J.P.b ∧ ∃ r : V → ℝ, Fractional r g x ∧
    (components D.P.b (fderiv ℝ g x)).det = (r x ^ (n+2))⁻¹ ∧
    D.P.F =ᶠ[𝓝 x] r • (J.P.F ∘ g) ∧ D.P.B =ᶠ[𝓝 x] r • (J.P.B ∘ g)

theorem flux_eq (hα : IsSmoothForm I 2 α) (hd : u ∈ D.U) (hj : u ∈ J.U)
    (hc : D.Compatible J u) : D.flux α u = J.flux α u := by
  obtain ⟨hb,r,hr,hdg,hF,hB⟩ := hc
  let g := J.σ ∘ D.P.ψ
  have he : g (D.σ u) = J.σ u := by simp only [g,Function.comp_apply,D.right u hd]
  have hf : DifferentiableAt ℝ J.P.F (g (D.σ u)) :=
    he.symm ▸ (J.defining u hj).differentiableAt (by norm_num)
  have hp : J.P.F (g (D.σ u)) ≠ 0 := he.symm ▸ (J.positive u hj).ne'
  have hs : ContDiffAt ℝ 2 J.P.B (g (D.σ u)) :=
    he.symm ▸ (J.support u hj).of_le (by norm_num)
  have ht : D.flatFlux α (D.σ u) = parameterPull D.P.ψ (J.flux α) (D.σ u) := by
    have hz := hr.flux_transform D.P.b hdg hf hp hF hs hB
      ((J.P.pull_contDiff hα).differentiable (by norm_num) _) (D.pull_transition J hj hd α)
    have ht := (D.pull_transition J hj hd (J.flux α)).self_of_nhds
    have he' : parameterPull J.P.ψ (J.flux α) (g (D.σ u)) = J.flatFlux α (g (D.σ u)) := by
      rw [he]
      exact (J.pull_flux α hj).self_of_nhds
    rw [ht]
    dsimp only
    erw [he']
    unfold flatFlux
    rw [← hb]
    exact hz
  have hc := mpullback_comp_at ((D.smooth u hd).mdifferentiableAt (by norm_num))
    ((D.P.smooth _).mdifferentiableAt (by norm_num)) (J.flux α)
  rw [(D.right_near hd).mpullback_eq (I := I) (I' := I) (J.flux α),mpullback_id] at hc
  rw [hc]
  ext z
  rw [flux,mpullback_apply,mpullback_apply,ht]
  rfl

theorem glue {ι : Type*} (S : ι → Section I M V n) {f : M → ℝ} {t : ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f) (ht : 0 < t) (hα : IsSmoothForm I 2 α)
    (hc : ∀ u, 0 < f u → ∃ i, u ∈ (S i).U)
    (he : ∀ i j u, u ∈ (S i).U → u ∈ (S j).U → (S i).Compatible (S j) u) :
    ∃ Φ : RoughForm I M ℝ n, IsSmoothForm I 1 Φ ∧
      ∀ i u, u ∈ (S i).U → t ≤ f u →
        parameterPull (S i).P.ψ Φ =ᶠ[𝓝 ((S i).σ u)] (S i).flatFlux α := by
  obtain ⟨Φ,hΦ,ha⟩ := level_extension (fun i => (S i).flux α) hf ht
    (fun i => (S i).isOpen) hc (fun i _ => (S i).flux_regular hα)
    (fun i j _ hi hj => (S i).flux_eq (S j) hα hi hj (he i j _ hi hj))
  refine ⟨Φ,hΦ,fun i u hu htu => ?_⟩
  have hψ : Tendsto (S i).P.ψ (𝓝 ((S i).σ u)) (𝓝 u) :=
    by simpa only [(S i).right u hu] using
      ((S i).P.smooth ((S i).σ u)).continuousAt.tendsto
  refine EventuallyEq.trans ?_ ((S i).pull_flux α hu)
  filter_upwards [hψ.eventually (ha i u hu htu)] with y hy
  unfold parameterPull
  ext z
  erw [mpullback_apply,mpullback_apply,hy]

end

end Dar.Forms.Projective.Section
