module

public import Dar.FormGraphCore

@[expose] public section

/-!
# Transporting compactly supported forms to the sphere

A compact subset of a pole chart stays away from its equator.
Extending by zero across the equator therefore preserves smoothness.
Pulling the extension and its derivative back recovers the Euclidean
form and its exterior derivative.
-/

open Module Metric Filter TauCeti Set
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Dar.Forms.Projective.Pole

noncomputable section

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {n k : ℕ} [Fact (finrank ℝ W = n+1+1)] (o : Orientation ℝ W (Fin (n+1+1)))
  (u : sphere (0 : W) 1) {v : sphere (0 : W) 1} (β : Plane n → Form (Plane n) k)

open Classical in
def poleExtend : RoughForm (𝓡 (n+1)) (sphere (0 : W) 1) ℝ k :=
  fun v => if 0 < ⟪(u : W),(v : W)⟫ then
    mpullback (𝓡 (n+1)) 𝓘(ℝ, Plane n) (σ o u) β v else 0

theorem poleExtend_near (hv : 0 < ⟪(u : W),(v : W)⟫) :
    ∀ᶠ z in 𝓝 v, poleExtend o u β z = mpullback (𝓡 (n+1)) 𝓘(ℝ, Plane n) (σ o u) β z := by
  have hc : Continuous (fun z : sphere (0 : W) 1 => ⟪(u : W),(z : W)⟫) :=
    continuous_const.inner continuous_subtype_val
  filter_upwards [(isOpen_lt continuous_const hc).mem_nhds hv] with z hz
  exact ite_eq_left hz

theorem poleExtend_zero (hb : HasCompactSupport β) (hv : ¬ 0 < ⟪(u : W),(v : W)⟫) :
    ∀ᶠ z in 𝓝 v, poleExtend o u β z = 0 := by
  have hc := (hb.image (smooth_ψ o u).continuous).isClosed
  have hn : v ∉ ψ o u '' tsupport β := by
    rintro ⟨x,_,rfl⟩
    exact hv (pole_positive o u x)
  filter_upwards [hc.isOpen_compl.mem_nhds hn] with z hz
  unfold poleExtend
  split_ifs with h
  · have hx : σ o u z ∉ tsupport β := fun h' => hz ⟨_,h',ψ_σ o u h⟩
    ext w
    erw [mpullback_apply]
    have he := image_eq_zero_of_notMem_tsupport hx
    change β (σ o u z) _ = _
    rw [he]
    rfl
  · rfl

def poleForm (hβ : ContDiff ℝ ∞ β) (hb : HasCompactSupport β) :
    SmoothForm (𝓡 (n+1)) (sphere (0 : W) 1) ℝ k := by
  refine ⟨poleExtend o u β,IsSmoothForm.mem_smoothBundleForms ?_⟩
  rw [isSmoothForm_def]
  intro v
  by_cases hv : 0 < ⟪(u : W),(v : W)⟫
  · have h := ContMDiffAt.mpullback_form («ω» := β)
      (smoothAt_model (φ := β) hβ.contDiffAt) (smooth_σ o u hv) (by simp)
    apply h.congr_of_eventuallyEq
    filter_upwards [poleExtend_near o u β hv] with z hz
    rw [hz]
  · have h : IsSmoothForm (𝓡 (n+1)) ∞
        (0 : RoughForm (𝓡 (n+1)) (sphere (0 : W) 1) ℝ k) := IsSmoothForm.zero _
    apply (h.contMDiff v).congr_of_eventuallyEq
    filter_upwards [poleExtend_zero o u β hb hv] with z hz
    rw [hz]
    rfl

theorem poleForm_pull (hβ : ContDiff ℝ ∞ β) (hb : HasCompactSupport β) :
    parameterPull (ψ o u) (poleForm o u β hβ hb).val = β := by
  funext x
  have hx := pole_positive o u x
  have h := mpullback_comp_at ((smooth_ψ o u x).mdifferentiableAt (by simp))
    ((smooth_σ o u hx).mdifferentiableAt (by simp)) β
  erw [show σ o u ∘ ψ o u = id from funext (σ_ψ o u),mpullback_id] at h
  refine Eq.trans ?_ h.symm
  unfold parameterPull
  ext z
  erw [mpullback_apply,mpullback_apply]
  change poleExtend o u β (ψ o u x) _ = _
  rw [(poleExtend_near o u β hx).self_of_nhds]

omit [FiniteDimensional ℝ W] in
theorem pull_differential (α : SmoothForm (𝓡 (n+1)) (sphere (0 : W) 1) ℝ k) :
    parameterPull (ψ o u) (mextDerivₗ (𝓡 (n+1)) k α).val =
      extDeriv (parameterPull (ψ o u) α.val) := by
  funext x
  have hψ := (ψ_smooth o u x).of_le (m := 2) (by norm_num)
  have he := mpullback_mextDeriv_at hψ ((α.isSmoothForm.of_le (m := 1)
    (by simp)).contMDiff _)
  rw [mextDeriv_eq_extDeriv] at he
  rw [mextDerivₗ_apply]
  exact he

theorem poleForm_differential (hβ : ContDiff ℝ ∞ β) (hb : HasCompactSupport β) :
    parameterPull (ψ o u) (mextDerivₗ (𝓡 (n+1)) k (poleForm o u β hβ hb)).val =
      extDeriv β := by
  rw [pull_differential,poleForm_pull]

theorem pull_zero {α : RoughForm (𝓡 (n+1)) (sphere (0 : W) 1) ℝ k}
    (ha : ∀ᶠ z in 𝓝 u, α z = 0) :
    parameterPull (ψ o u) α =ᶠ[𝓝 0] fun _ => 0 := by
  have hψ : Tendsto (ψ o u) (𝓝 0) (𝓝 u) := by
    simpa only [ψ_zero] using (smooth_ψ o u 0).continuousAt.tendsto
  filter_upwards [hψ.eventually ha] with y hy
  unfold parameterPull
  ext z
  erw [mpullback_apply,hy]
  rfl

omit [FiniteDimensional ℝ W] in
theorem differential_zero {x : Plane n} (h : β =ᶠ[𝓝 x] fun _ => 0) :
    extDeriv β x = 0 := by
  rw [extDeriv,h.fderiv_eq,(hasFDerivAt_const _ _).fderiv]
  ext z
  simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply]

variable {H Z : W → ℝ} {p t : ℝ}

theorem pole_absolute (hH : Support H) (hZ : Support Z) (hp : p ∈ Icc (0 : ℝ) 1)
    (ht : 0 < t) {β : Plane n → Form (Plane n) (k+1)}
    (hβ : ContDiff ℝ ∞ β) (hb : HasCompactSupport β)
    (h : ∀ x, onSphere (Z-H) (ψ o u x) = t →
      let N := levelNormal ((H + p • (Z-H)) ∘ lift o u) (onSphere (Z-H) ∘ ψ o u) x
      (β x).curryLeft N = 0 ∧ (extDeriv β x).curryLeft N = 0) :
    let α := poleForm o u β hβ hb
    Absolute o H Z p t α.val ∧ Absolute o H Z p t (mextDerivₗ (𝓡 (n+1)) (k+1) α).val := by
  intro α
  have off (v : sphere (0 : W) 1) (hv : ¬ 0 < ⟪(u : W),(v : W)⟫) :
      parameterPull (ψ o v) α.val =ᶠ[𝓝 0] fun _ => 0 :=
    pull_zero o v (poleExtend_zero o u β hb hv)
  have pos (v : sphere (0 : W) 1) : 0 < ⟪(v : W),(v : W)⟫ := by
    simpa only [ψ_zero] using pole_positive o v 0
  constructor
  · apply absolute_of_local o hH hZ hp ht
    intro v hv
    by_cases huv : 0 < ⟪(u : W),(v : W)⟫
    · refine ⟨u,huv,?_⟩
      unfold α
      rw [poleForm_pull]
      exact (h _ (by rwa [ψ_σ o u huv])).1
    · refine ⟨v,pos v,?_⟩
      rw [σ_self,(off v huv).self_of_nhds]
      rfl
  · apply absolute_of_local o hH hZ hp ht
    intro v hv
    by_cases huv : 0 < ⟪(u : W),(v : W)⟫
    · refine ⟨u,huv,?_⟩
      rw [pull_differential]
      unfold α
      rw [poleForm_pull]
      exact (h _ (by rwa [ψ_σ o u huv])).2
    · refine ⟨v,pos v,?_⟩
      rw [σ_self,pull_differential,differential_zero _ (off v huv)]
      rfl

end

end Dar.Forms.Projective.Pole
