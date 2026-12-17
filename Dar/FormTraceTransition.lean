module

public import Dar.FormAbsoluteTransition

@[expose] public section

/-!
# Covariant trace on changes of pole

A normalized frame transports to a normalized frame on the other
chart. Contracting the transformed connection in these frames shows
that the local traces represent the same differential form.
-/

open Module Filter TauCeti Set
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Dar.Forms.Projective

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n k : ℕ}

theorem Fractional.trace_transform {F H G B r : V → ℝ}
    {α β : V → Form V (k+1)} {g : V → V} {x : V}
    (b : OrthonormalBasis (Fin (n+1)) ℝ V) (h : Fractional r g x)
    (hs : ContDiffAt ℝ 2 B x) (hm : ∀ v : V, v ≠ 0 → 0 < metric G B x v v)
    (hF : DifferentiableAt ℝ F (g x)) (hx : F (g x) ≠ 0) (hG : G =ᶠ[𝓝 x] r • (F ∘ g))
    (hH : ContDiffAt ℝ 2 H (g x)) (hB : B =ᶠ[𝓝 x] r • (H ∘ g))
    (hα : DifferentiableAt ℝ α (g x))
    (hβ : β =ᶠ[𝓝 x] fun y => (α (g y)).compContinuousLinearMap (fderiv ℝ g y)) :
    metricTrace b G B β x =
      (metricTrace b F H α (g x)).compContinuousLinearMap (fderiv ℝ g x) := by
  obtain ⟨A,hA⟩ := exists_normalized hs hm
  let D := (fderiv ℝ g x).comp A
  have hD (v w : V) : metric F H (g x) (D v) (D w) = ⟪v,w⟫ := by
    rw [← hA v w,← tensor_inner,← tensor_inner,h.tensor_transform hG hH hB,
      ContinuousLinearMap.comp_apply (ContinuousLinearMap.adjoint _),
      ContinuousLinearMap.adjoint_inner_left]
    rfl
  have he : chartFirst b A G β x = chartFirst b D F α (g x) := by
    funext i
    rw [chartFirst,chartFirst,h.covariant_transform hF hx hG hα hβ]
    rfl
  have ht := metricTrace_frame b hA β
  rw [he,← metricTrace_frame b hD] at ht
  ext z
  choose v hv using fun i => (normalized_invertible hA).surjective (z i)
  have hz : z = A ∘ v := (funext hv).symm
  rw [hz]
  exact congrArg (fun η => η v) ht

namespace Section

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (D J : Section I M V n) {u : M} {α : RoughForm I M ℝ (k+1)}

def flatTrace (α : RoughForm I M ℝ (k+1)) : RoughForm 𝓘(ℝ, V) V ℝ k :=
  metricTrace D.P.b D.P.F D.P.B (parameterPull D.P.ψ α)

def traceField (α : RoughForm I M ℝ (k+1)) : RoughForm I M ℝ k :=
  mpullback I 𝓘(ℝ, V) D.σ (D.flatTrace α)

omit [IsManifold I ∞ M] in
theorem pull_traceField (α : RoughForm I M ℝ (k+1)) (hu : u ∈ D.U) :
    parameterPull D.P.ψ (D.traceField α) =ᶠ[𝓝 (D.σ u)] D.flatTrace α := by
  have hj : D.U ∈ 𝓝 (D.P.ψ (D.σ u)) := by
    rw [D.right u hu]
    exact D.isOpen.mem_nhds hu
  filter_upwards [(D.P.smooth (D.σ u)).continuousAt.preimage_mem_nhds hj,
    eventually_eventually_nhds.mpr (D.left u hu)] with y hy he
  have hb := mpullback_comp_at ((D.P.smooth y).mdifferentiableAt (by norm_num))
    ((D.smooth _ hy).mdifferentiableAt (by norm_num)) (D.flatTrace α)
  change D.σ ∘ D.P.ψ =ᶠ[𝓝 y] id at he
  rw [he.mpullback_eq (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, V)) (D.flatTrace α),mpullback_id] at hb
  exact hb.symm

theorem traceField_eq (hα : IsSmoothForm I 2 α) (hd : u ∈ D.U) (hj : u ∈ J.U)
    (hc : D.Compatible J u) : D.traceField α u = J.traceField α u := by
  obtain ⟨hb,r,hr,hdg,hF,hB⟩ := hc
  let g := J.σ ∘ D.P.ψ
  have he : g (D.σ u) = J.σ u := by simp only [g,Function.comp_apply,D.right u hd]
  have hf : DifferentiableAt ℝ J.P.F (g (D.σ u)) :=
    he.symm ▸ (J.defining u hj).differentiableAt (by norm_num)
  have hp : J.P.F (g (D.σ u)) ≠ 0 := he.symm ▸ (J.positive u hj).ne'
  have hs : ContDiffAt ℝ 2 J.P.B (g (D.σ u)) :=
    he.symm ▸ (J.support u hj).of_le (by norm_num)
  have ht : D.flatTrace α (D.σ u) = parameterPull D.P.ψ (J.traceField α) (D.σ u) := by
    have hz := hr.trace_transform D.P.b ((D.support u hd).of_le (by norm_num)) (D.metric_pos hd) hf hp hF hs hB
      ((J.P.pull_contDiff hα).differentiable (by norm_num) _) (D.pull_transition J hj hd α)
    have ht := (D.pull_transition J hj hd (J.traceField α)).self_of_nhds
    have he' : parameterPull J.P.ψ (J.traceField α) (g (D.σ u)) = J.flatTrace α (g (D.σ u)) := by
      rw [he]
      exact (J.pull_traceField α hj).self_of_nhds
    rw [ht]
    dsimp only
    erw [he']
    unfold flatTrace
    rw [← hb]
    exact hz
  have hc := mpullback_comp_at ((D.smooth u hd).mdifferentiableAt (by norm_num))
    ((D.P.smooth _).mdifferentiableAt (by norm_num)) (J.traceField α)
  rw [(D.right_near hd).mpullback_eq (I := I) (I' := I) (J.traceField α),mpullback_id] at hc
  rw [hc]
  ext z
  rw [traceField,mpullback_apply,mpullback_apply,ht]
  rfl

end Section

end

end Dar.Forms.Projective
