module

public import Dar.FormGreenFormula
public import Dar.FormSectionGlue

@[expose] public section

/-!
# Compatibility of the Green boundary forms

The two forms in the Green pairing transform by ordinary pullback.
The determinant of the projective transition cancels the extra
factor in the coordinate volume form. A scalar cutoff away from the
level then produces a global form for Stokes' theorem.
-/

open Module Filter TauCeti Bundle Set
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Dar.Forms.Projective

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {n k : ℕ}

theorem Fractional.green_transform {F H G B r : V → ℝ} {g : V → V} {x : V}
    (b : OrthonormalBasis (Fin (n+1)) ℝ V) (h : Fractional r g x)
    (hd : (components b (fderiv ℝ g x)).det = (r x ^ (n+2))⁻¹)
    (hG : G =ᶠ[𝓝 x] r • (F ∘ g)) (hH : ContDiffAt ℝ 2 H (g x))
    (hB : B =ᶠ[𝓝 x] r • (H ∘ g)) (β : V → Form V k) (α : V → Form V (k+1))
    {β' : V → Form V k} {α' : V → Form V (k+1)}
    (hβ : β' x = (β (g x)).compContinuousLinearMap (fderiv ℝ g x))
    (hα : α' x = (α (g x)).compContinuousLinearMap (fderiv ℝ g x)) :
    chartGreen b G B β' α' x =
      (chartGreen b F H β α (g x)).compContinuousLinearMap (fderiv ℝ g x) := by
  have hn : (components b (fderiv ℝ g x)).det ≠ 0 := by
    rw [hd]; exact inv_ne_zero (pow_ne_zero _ h.positive.ne')
  have hp := greenForm_pull b (tensor F H (g x)) (β (g x)) (α (g x))
    (invertible_of_component_det b hn) (density (n+1) F (g x))
  rw [chartGreen,chartGreen,h.tensor_transform hG hH hB,hβ,hα,
    density_transform b hG hd,← inv_smul_smul₀ hn
      ((greenForm b _ _ _ _).compContinuousLinearMap _),← hp]
  rw [greenForm,greenForm,mul_inv,mul_smul]

namespace Section

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (D J : Section I M V n) {u : M} (β : RoughForm I M ℝ k) (α : RoughForm I M ℝ (k+1))

def flatGreen : RoughForm 𝓘(ℝ, V) V ℝ n :=
  chartGreen D.P.b D.P.F D.P.B (parameterPull D.P.ψ β) (parameterPull D.P.ψ α)

def green : RoughForm I M ℝ n :=
  mpullback I 𝓘(ℝ, V) D.σ (D.flatGreen β α)

variable {β α}

theorem all_contDiff (hβ : IsSmoothForm I 2 β) :
    ContDiff ℝ 2 (parameterPull D.P.ψ β) := by
  have h : ContMDiff 𝓘(ℝ, V) I (2+1) D.P.ψ := by norm_num; exact D.P.smooth
  exact isSmoothForm_modelSpace_iff.mp (hβ.mpullback h)

theorem green_regular (hβ : IsSmoothForm I 2 β) (hα : IsSmoothForm I 2 α) (hu : u ∈ D.U) :
    RegularAt (D.green β α) u := by
  obtain ⟨A,hA⟩ := exists_normalized ((D.support u hu).of_le (by norm_num)) (D.metric_pos hu)
  have h := chartGreen_regular D.P.b ((D.defining u hu).of_le (by norm_num))
    (D.positive u hu).ne' (D.support u hu) (tensor_invertible (normalized_invertible hA) hA)
    ((D.all_contDiff hβ).contDiffAt.of_le (by norm_num))
    ((D.P.pull_contDiff hα).contDiffAt.of_le (by norm_num))
  exact ContMDiffAt.mpullback_form («ω» := D.flatGreen β α)
    (regularAt_model (φ := D.flatGreen β α) h) (D.smooth u hu) (by norm_num)

omit [IsManifold I ∞ M] in
theorem pull_green (hu : u ∈ D.U) :
    parameterPull D.P.ψ (D.green β α) =ᶠ[𝓝 (D.σ u)] D.flatGreen β α := by
  have hj : D.U ∈ 𝓝 (D.P.ψ (D.σ u)) := by
    rw [D.right u hu]
    exact D.isOpen.mem_nhds hu
  filter_upwards [(D.P.smooth (D.σ u)).continuousAt.preimage_mem_nhds hj,
    eventually_eventually_nhds.mpr (D.left u hu)] with y hy he
  have hb := mpullback_comp_at ((D.P.smooth y).mdifferentiableAt (by norm_num))
    ((D.smooth _ hy).mdifferentiableAt (by norm_num)) (D.flatGreen β α)
  change D.σ ∘ D.P.ψ =ᶠ[𝓝 y] id at he
  rw [he.mpullback_eq (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, V)) (D.flatGreen β α),mpullback_id] at hb
  exact hb.symm

omit [IsManifold I ∞ M] in
theorem green_eq (hd : u ∈ D.U) (hj : u ∈ J.U)
    (hc : D.Compatible J u) : D.green β α u = J.green β α u := by
  obtain ⟨hb,r,hr,hdg,hF,hB⟩ := hc
  let g := J.σ ∘ D.P.ψ
  have he : g (D.σ u) = J.σ u := by simp only [g,Function.comp_apply,D.right u hd]
  have hs : ContDiffAt ℝ 2 J.P.B (g (D.σ u)) :=
    he.symm ▸ (J.support u hj).of_le (by norm_num)
  have ht : D.flatGreen β α (D.σ u) = parameterPull D.P.ψ (J.green β α) (D.σ u) := by
    have hz := hr.green_transform D.P.b hdg hF hs hB
      (parameterPull J.P.ψ β) (parameterPull J.P.ψ α)
      (β' := parameterPull D.P.ψ β) (α' := parameterPull D.P.ψ α)
      (D.pull_transition J hj hd β).self_of_nhds (D.pull_transition J hj hd α).self_of_nhds
    have ht := (D.pull_transition J hj hd (J.green β α)).self_of_nhds
    have he' : parameterPull J.P.ψ (J.green β α) (g (D.σ u)) = J.flatGreen β α (g (D.σ u)) := by
      rw [he]
      exact (J.pull_green hj).self_of_nhds
    rw [ht]
    dsimp only
    erw [he']
    unfold flatGreen
    rw [← hb]
    exact hz
  have hc := mpullback_comp_at ((D.smooth u hd).mdifferentiableAt (by norm_num))
    ((D.P.smooth _).mdifferentiableAt (by norm_num)) (J.green β α)
  rw [(D.right_near hd).mpullback_eq (I := I) (I' := I) (J.green β α),mpullback_id] at hc
  rw [hc]
  ext z
  rw [green,mpullback_apply,mpullback_apply,ht]
  rfl

theorem glue_green {ι : Type*} (S : ι → Section I M V n) {f : M → ℝ} {t : ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f) (ht : 0 < t)
    (hβ : IsSmoothForm I 2 β) (hα : IsSmoothForm I 2 α)
    (hc : ∀ u, 0 < f u → ∃ i, u ∈ (S i).U)
    (he : ∀ i j u, u ∈ (S i).U → u ∈ (S j).U → (S i).Compatible (S j) u) :
    ∃ Φ : RoughForm I M ℝ n, IsSmoothForm I 1 Φ ∧
      ∀ i u, u ∈ (S i).U → t ≤ f u →
        parameterPull (S i).P.ψ Φ =ᶠ[𝓝 ((S i).σ u)] (S i).flatGreen β α := by
  obtain ⟨Φ,hΦ,ha⟩ := level_extension (fun i => (S i).green β α) hf ht
    (fun i => (S i).isOpen) hc (fun i _ => (S i).green_regular hβ hα)
    (fun i j _ hi hj => (S i).green_eq (S j) hi hj (he i j _ hi hj))
  refine ⟨Φ,hΦ,fun i u hu htu => ?_⟩
  have hψ : Tendsto (S i).P.ψ (𝓝 ((S i).σ u)) (𝓝 u) :=
    by simpa only [(S i).right u hu] using
      ((S i).P.smooth ((S i).σ u)).continuousAt.tendsto
  refine EventuallyEq.trans ?_ ((S i).pull_green hu)
  filter_upwards [hψ.eventually (ha i u hu htu)] with y hy
  unfold parameterPull
  ext z
  erw [mpullback_apply,mpullback_apply,hy]

end Section

end

end Dar.Forms.Projective
