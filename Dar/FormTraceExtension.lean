module

public import Dar.FormTraceSmooth
public import Dar.FormExactVariation

@[expose] public section

/-!
# A smooth representative of the covariant trace

The pole coordinates and their inverses are smooth on hemispheres.
On every positive level the trace of a smooth form thus admits a
global smooth representative, in all degrees.
-/

open Module Metric Filter TauCeti Set
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Dar.Forms.Projective.Pole

noncomputable section

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {n k : ℕ} [Fact (finrank ℝ W = n+1+1)] (o : Orientation ℝ W (Fin (n+1+1)))
  (u : sphere (0 : W) 1) {F B H Z : W → ℝ} {p t : ℝ}

theorem smooth_sphere (hs : SmoothAway F) :
    ContMDiff (𝓡 (n+1)) 𝓘(ℝ, ℝ) ∞ (onSphere F) :=
  fun v => (hs _ (ne_zero_of_mem_unit_sphere v)).contMDiffAt.comp v (contMDiff_coe_sphere v)

theorem smooth_ψ : ContMDiff 𝓘(ℝ, Plane n) (𝓡 (n+1)) ∞ (ψ o u) :=
  (((radius_smooth o u).inv (fun x => (radius_pos o u x).ne')).smul (lift_smooth o u)
    ).contMDiff.codRestrict_sphere (fun x => (ψ o u x).property)

theorem smooth_σ [FiniteDimensional ℝ W] {v : sphere (0 : W) 1} (hv : 0 < ⟪(u : W),(v : W)⟫) :
    ContMDiffAt (𝓡 (n+1)) 𝓘(ℝ, Plane n) ∞ (σ o u) v := by
  have h : ContDiffAt ℝ ∞ (fun z : W => coords o u (⟪(u : W),z⟫⁻¹ • z)) (v : W) :=
    (coords o u).contDiff.contDiffAt.comp _ (((innerSL ℝ (u : W)).contDiff.contDiffAt.inv
      hv.ne').smul contDiffAt_id)
  exact h.contMDiffAt.comp v (contMDiff_coe_sphere v)

theorem smooth_pull (α : SmoothForm (𝓡 (n+1)) (sphere (0 : W) 1) ℝ k) :
    ContDiff ℝ ∞ (parameterPull (ψ o u) α.val) := by
  have h : ContMDiff 𝓘(ℝ, Plane n) (𝓡 (n+1)) (∞+1) (ψ o u) := by
    simpa using smooth_ψ o u
  exact isSmoothForm_modelSpace_iff.mp (α.isSmoothForm.mpullback h)

theorem SmoothAway.difference (h : SmoothAway H) (z : SmoothAway Z) : SmoothAway (Z-H) :=
  fun x hx => (z x hx).sub (h x hx)

theorem SmoothAway.segment (h : SmoothAway H) (z : SmoothAway Z) (p : ℝ) :
    SmoothAway (H + p • (Z-H)) :=
  fun x hx => (h x hx).add (contDiffAt_const.smul (h.difference z x hx))

variable [FiniteDimensional ℝ W] (hF : Defining F) (hB : Support B)
  (hs : SmoothAway F) (hb : SmoothAway B)

include hs hb in
theorem trace_smooth (α : SmoothForm (𝓡 (n+1)) (sphere (0 : W) 1) ℝ (k+1))
    {v : sphere (0 : W) 1} (hv : v ∈ (chart o u hF hB).U) :
    SmoothAt ((chart o u hF hB).traceField α.val) v := by
  let D := chart o u hF hB
  obtain ⟨A,hA⟩ := exists_normalized ((D.support v hv).of_le (by norm_num)) (D.metric_pos hv)
  have h : ContDiffAt ℝ ∞ (metricTrace D.P.b D.P.F D.P.B
      (parameterPull D.P.ψ α.val)) (D.σ v) :=
    metricTrace_smooth D.P.b (smooth_lift o u hs).contDiffAt (D.positive v hv).ne'
      (smooth_lift o u hb).contDiffAt (tensor_invertible (normalized_invertible hA) hA)
      (smooth_pull o u α).contDiffAt
  exact ContMDiffAt.mpullback_form («ω» := D.flatTrace α.val)
    (smoothAt_model (φ := D.flatTrace α.val) h) (smooth_σ o u hv.2) (by simp)

include hF hB hs hb in
theorem trace_extension (ht : 0 < t)
    (α : SmoothForm (𝓡 (n+1)) (sphere (0 : W) 1) ℝ (k+1)) :
    ∃ β : SmoothForm (𝓡 (n+1)) (sphere (0 : W) 1) ℝ k,
      HasTrace o F B t (asField α) (asField β) := by
  let D := fun u => chart o u hF hB
  obtain ⟨β,hβ,h⟩ := smooth_extension (fun i => (D i).traceField α.val)
    (smooth_sphere (n := n) hs) ht (fun i => (D i).isOpen)
    (fun v hv => ⟨v,mem_center o v hF hB hv⟩)
    (fun i _ hi => trace_smooth o i hF hB hs hb α hi)
    (fun i j v hi hj => (D i).traceField_eq (D j) (α.isSmoothForm.of_le (by simp))
      hi hj (compatible o i hF hB j v hi hj))
  refine ⟨⟨β,hβ.mem_smoothBundleForms⟩,fun v hv => ?_⟩
  have hm := mem_center o v hF hB (ht.trans hv)
  have he := ((D v).pull_traceField α.val hm).self_of_nhds
  simp only [D,Section.flatTrace,chart,patch,σ_self] at he
  change centerTrace o F B α.val v = center o β v
  refine he.symm.trans ?_
  unfold center parameterPull
  ext z
  have hi : β (ψ o v 0) = (D v).traceField α.val (ψ o v 0) := by
    rw [ψ_zero]
    exact (h v v hm hv.le).self_of_nhds
  rw [mpullback_apply,mpullback_apply,hi]
  rfl

end

end Dar.Forms.Projective.Pole
