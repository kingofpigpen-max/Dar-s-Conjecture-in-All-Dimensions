module

public import Dar.FormMirrorTransport

@[expose] public section

/-!
# Locality of the graph derivatives

A smoothed field may have a nonzero boundary value. Its two
derivatives only need to be localized on the open level.
-/

open Module Metric Filter TauCeti Set MeasureTheory TopologicalSpace ContinuousLinearMap
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Dar.Forms.Projective.Pole

open Halfspace Vanishing

noncomputable section

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {n k : ℕ} [Fact (finrank ℝ W = n+1+1)] {o : Orientation ℝ W (Fin (n+1+1))}
  {u : sphere (0 : W) 1} {H Z F B : W → ℝ} {t p : ℝ} {e z : Plane n}

theorem trace_congr {α β : Plane n → Form (Plane n) (k+1)}
    (h : α =ᶠ[𝓝 z] β) (f g : Plane n → ℝ) :
    metricTrace (Fitted.basis n) f g α z = metricTrace (Fitted.basis n) f g β z := by
  simp only [metricTrace,covariantLinear,LinearMap.coe_mk,AddHom.coe_mk,covariant,
    h.self_of_nhds,h.fderiv_eq]

namespace LocalChart

variable (L : LocalChart o F B t e) (hF : Defining F) (hB : Support B) (ht : 0 < t)

def confined (a : fields W n k) : Prop :=
  ∀ v, t < onSphere F v → v ∉ L.A.param '' tsupport L.C.θ → a.val v = 0

theorem confined_of_localized {a : fields W n k}
    (ha : a ∈ L.A.localized (tsupport L.C.θ) k) : L.confined a := by
  intro v hv hv'
  by_cases h : v ∈ L.A.region
  · let x := L.A.read v
    have hx : x ∈ L.A.D.target := L.A.read_mem h
    have he : L.A.param x = v := L.A.param_read h
    have hy : x ∈ L.A.active := ⟨hx,(L.A.side_param hx).mp (by rwa [he])⟩
    have hn := ha.2 x hy (fun hm => hv' ⟨_,hm,he⟩)
    have hz : parameterPull (ψ o L.u) a.val (L.A.D.symm x) =
        parameterPull (ψ o L.u) (0 : fields W n k).val (L.A.D.symm x) := by
      rw [← L.A.pull_forward hx,hn,Submodule.coe_zero,parameterPull,mpullback_zero]
      rfl
    rw [← he]
    exact pull_faithful hz
  · exact ha.1 v h

include hF in
theorem off_support {a : fields W n k} (ha : L.confined a)
    (hv : t < onSphere F u) (hv' : u ∉ L.A.param '' tsupport L.C.θ) :
    parameterPull (ψ o u) a.val =ᶠ[𝓝 0]
      parameterPull (ψ o u) (0 : fields W n k).val := by
  have hc : IsClosed (L.A.param '' tsupport L.C.θ) :=
    (IsCompact.image_of_continuousOn L.C.compact fun z hz =>
      (L.A.smooth_param (L.C.inside hz)).continuousAt.continuousWithinAt).isClosed
  have ho := isOpen_lt (continuous_const (y := t)) (hF.onSphere_smooth (n := n)).continuous
  have hm : Tendsto (ψ o u) (𝓝 0) (𝓝 u) := by
    simpa only [ψ_zero] using (ψ_smooth o u 0).continuousAt.tendsto
  filter_upwards [hm (ho.mem_nhds hv),hm (hc.isOpen_compl.mem_nhds hv')] with z hz hz'
  exact pull_same_value (ha _ hz hz')

include hF in
theorem confined_d {a : fields W n k} {da : fields W n (k+1)}
    (ha : L.confined a) (hd : HasD o F t a da) : L.confined da := by
  intro v hv hv'
  apply center_faithful (o := o) (β := (0 : fields W n (k+1)).val)
  change valueMap o v da = valueMap o v 0
  rw [← hd v hv,map_zero,← map_zero (dMap o v (k := k))]
  exact (L.off_support hF ha hv hv').extDeriv_eq

include hF in
theorem confined_trace {a : fields W n (k+1)} {da : fields W n k}
    (ha : L.confined a) (hd : HasTrace o F B t a da) : L.confined da := by
  intro v hv hv'
  apply center_faithful (o := o) (β := (0 : fields W n k).val)
  change valueMap o v da = valueMap o v 0
  rw [← hd v hv,map_zero,← map_zero (traceMap o F B v (k := k))]
  exact trace_congr (L.off_support hF ha hv hv') _ _

theorem off_pair {a b : fields W n k} (ha : a.val u = 0) :
    fieldPair o F B a.val b.val u = 0 := by
  have hm : a.val (ψ o u 0) = 0 := by rwa [ψ_zero]
  have he : center o a.val u = 0 := by
    ext w
    unfold center parameterPull
    erw [mpullback_apply,hm]
    rfl
  unfold fieldPair
  rw [he]
  have h₁ : centerPair o F B u (0 : Form (Plane n) k) (center o b.val u) =
      0 * centerPair o F B u 0 (center o b.val u) := by
    simpa only [zero_smul] using
      centerPair_smul o (F := F) (B := B) (u := u) 0 (0 : Form (Plane n) k) (center o b.val u)
  exact h₁.trans (zero_mul _)

variable [MeasurableSpace W] [BorelSpace W]

include hF hB ht in
theorem confined_integral (a b : fields W n k) (h : L.confined a ∨ L.confined b) :
    IntegrableOn (L.A.localPair a b) L.patch ∧
      fieldIntegral o F B t a b = ∫ z in L.patch, L.A.localPair a b z := by
  have hm := L.measurable_patch
  have ha : L.A.param '' L.patch ⊆ {v | t < onSphere F v} := by
    rintro _ ⟨z,hz,rfl⟩
    exact (L.A.side_param hz.2.1).mpr hz.2.2
  obtain ⟨hc,hi⟩ := L.A.param_change hF hB hm (fun _ hz => hz.2.1)
    (fieldPair o F B a.val b.val)
  have he : EqOn (fun z => L.A.jac z * fieldPair o F B a.val b.val (L.A.param z))
      (L.A.localPair a b) L.patch := fun _ hz => L.A.pair_eq hF hB hz.2.1 _ _
  have hi' := hi.mp ((fieldPair_integrable o hF hB ht a.prop b.prop).mono_set ha)
  refine ⟨hi'.congr_fun he hm,Eq.trans ?_ (hc.trans (setIntegral_congr_fun hm he))⟩
  have hs := measurableSet_lt (measurable_const (a := t))
    (hF.onSphere_smooth (n := n)).continuous.measurable
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hs ha
  intro v hv
  have hz : v ∉ L.A.param '' tsupport L.C.θ := by
    rintro ⟨z,hz,rfl⟩
    have hd := L.C.inside hz
    exact hv.2 ⟨z,⟨hz,hd,(L.A.side_param hd).mp hv.1⟩,rfl⟩
  rcases h with h|h
  · exact off_pair (h v hv.1 hz)
  · unfold fieldPair
    rw [centerPair_symm o hF hB (ht.trans hv.1)]
    exact off_pair (h v hv.1 hz)

end LocalChart

end

end Dar.Forms.Projective.Pole
