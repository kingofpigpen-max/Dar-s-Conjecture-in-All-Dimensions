module

public import Dar.FormMirrorSupport

@[expose] public section

/-!
# Applying the local estimate to a pair of spherical fields
-/

open Module Metric Filter TauCeti Set MeasureTheory TopologicalSpace ContinuousLinearMap
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Dar.Forms.Projective.Pole

open Halfspace Vanishing

noncomputable section

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {n k : ℕ} [Fact (finrank ℝ W = n+1+1)] {o : Orientation ℝ W (Fin (n+1+1))}
  {u : sphere (0 : W) 1} {H Z F B : W → ℝ} {t p : ℝ} {e z : Plane n}

namespace LocalChart

variable (L : LocalChart o F B t e) (hF : Defining F) (hB : Support B) (ht : 0 < t)
  (θ : Plane n → ℝ) (φ : ContDiffBump (0 : Plane n)) {r : ℝ} (hr : 0 < r)

def Prepared (c : L.Input k) (a : fields W n k) : Prop :=
  L.confined a ∧ ∀ z ∈ L.A.D.target,
    parameterPull L.A.param a.val z = θ z • regular e L.measurable_patch φ hr c z

theorem prepared_piece (c : L.Input k) :
    L.Prepared L.C.θ φ hr c (L.piece φ hr c) :=
  ⟨L.confined_of_localized (L.localized_piece φ hr c),
    fun _ hz => L.pull_insert (regular_smooth e L.measurable_patch φ hr c) hz⟩

theorem pull_prepared {c : L.Input k} {a : fields W n k}
    (ha : L.Prepared θ φ hr c a) (hz : z ∈ L.A.D.target) :
    parameterPull (ψ o L.u) a.val =ᶠ[𝓝 (L.A.D.symm z)]
      L.A.insertField θ (regular e L.measurable_patch φ hr c) := by
  filter_upwards [L.A.D.open_source.mem_nhds (L.A.D.map_target hz)] with x hx
  have hm := L.A.D.map_source hx
  have he := L.A.pull_forward hm a.val
  rw [ha.2 _ hm,Halfspace.FlatChart.forward,L.A.D.left_inv hx] at he
  rw [← he]
  rfl

variable [MeasurableSpace W] [BorelSpace W]

include hF hB ht in
theorem prepared_derivative {c : L.Input k} {a : fields W n k} {da : fields W n (k+1)}
    (ha : L.Prepared θ φ hr c a) (hd : HasD o F t a da) (b : fields W n (k+1)) :
    L.DifferentialTerm θ φ hr c (L.readField _ b) (L.A.localPair da b) ∧
      fieldIntegral o F B t da b = ∫ z in L.patch, L.A.localPair da b z := by
  have hi := L.confined_integral hF hB ht da b (.inl (L.confined_d hF ha.1 hd))
  refine ⟨⟨hi.1,?_⟩,hi.2⟩
  filter_upwards [ae_restrict_mem L.measurable_patch,L.readField_eq b] with x hx hb
  have he : parameterPull L.A.param a.val =ᶠ[𝓝 x]
      fun z => θ z • regular e L.measurable_patch φ hr c z := by
    filter_upwards [L.A.D.open_target.mem_nhds hx.2.1] with y hy using ha.2 y hy
  have h := hd.pull (L.A.smooth_param hx.2.1) ((L.A.side_param hx.2.1).mpr hx.2.2)
  rw [Fitted.localPair,h,he.extDeriv_eq,hb]

include hF hB ht in
theorem prepared_trace {c : L.Input (k+1)} {a : fields W n (k+1)} {da : fields W n k}
    (ha : L.Prepared θ φ hr c a) (hd : HasTrace o F B t a da) (b : fields W n k) :
    L.TraceTerm θ φ hr (L.readField _ b) c (L.A.localPair b da) ∧
      fieldIntegral o F B t b da = ∫ z in L.patch, L.A.localPair b da z := by
  have hi := L.confined_integral hF hB ht b da (.inr (L.confined_trace hF ha.1 hd))
  refine ⟨⟨hi.1,?_⟩,hi.2⟩
  filter_upwards [ae_restrict_mem L.measurable_patch,L.readField_eq b] with x hx hb
  have h := HasTrace.pull hF hB ht hd (u := L.u) (x := L.A.D.symm x)
    ((L.A.side_param hx.2.1).mpr hx.2.2)
  have hv : pullCLM (L.A.D.forward x) k (parameterPull L.A.param da.val x) =
      L.A.traceAt θ (regular e L.measurable_patch φ hr c) x :=
    (L.A.pull_forward hx.2.1 da.val).trans
      (h.trans (trace_congr (L.pull_prepared θ φ hr ha hx.2.1) _ _))
  rw [Fitted.localPair,← L.A.formPair_apply,L.A.formPair_eq,hv,hb]
  rfl

include hF hB ht in
theorem graph_estimate (hs : SmoothAway F) (hb : SmoothAway B)
    (hθ : ∀ z ∈ L.A.D.target, ContDiffAt ℝ ∞ θ z)
    (η : Plane n → ℝ) (hη : ∀ z ∈ L.A.D.target, ContDiffAt ℝ ∞ η z)
    (hreg : ∀ w, onSphere F w = t → mfderiv (𝓡 (n+1)) 𝓘(ℝ, ℝ) (onSphere F) w ≠ 0)
    (he : e = coordsBasis n 0) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r (hr : 0 < r) (a : fields W n k) (b : fields W n (k+1))
      {c : L.Input k} {d : L.Input (k+1)}
      {u : fields W n k} {v : fields W n (k+1)} {du : fields W n (k+1)} {dv : fields W n k},
      L.Scaled η (L.readField _ a) c → L.Scaled θ (L.readField _ b) d →
      L.Prepared θ φ hr c u → L.Prepared η φ hr d v →
      HasD o F t u du → HasTrace o F B t v dv →
        |fieldIntegral o F B t du b + fieldIntegral o F B t a dv| ≤
          C * ‖L.readField _ a‖ * ‖L.readField _ b‖ := by
  obtain ⟨C,hC,h⟩ := L.mirror_estimate hF hB hs hb θ hθ φ η hη hreg he k
  refine ⟨C,hC,fun r hr a b c d u v du dv hc hd hu hv hu' hv' => ?_⟩
  obtain ⟨hf,hf'⟩ := L.prepared_derivative hF hB ht θ φ hr hu hu' b
  obtain ⟨hg,hg'⟩ := L.prepared_trace hF hB ht η φ hr hv hv' a
  rw [hf',hg']
  exact h r hr _ _ _ _ hc hd _ _ hf hg

end LocalChart

end

end Dar.Forms.Projective.Pole
