module

public import Dar.FormMirrorEstimate

@[expose] public section

/-!
# Recovering the derivatives from the centered charts
-/

open Module Metric Filter TauCeti Set MeasureTheory TopologicalSpace ContinuousLinearMap
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Dar.Forms.Projective.Pole

open Halfspace Vanishing

noncomputable section

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {n k : ℕ} [Fact (finrank ℝ W = n+1+1)] {o : Orientation ℝ W (Fin (n+1+1))}
  {u : sphere (0 : W) 1} {H Z F B : W → ℝ} {t p : ℝ} {e z : Plane n}

variable (hF : Defining F) (hB : Support B) (ht : 0 < t)

omit [FiniteDimensional ℝ W] in
theorem pull_same_value {α β : RoughForm (𝓡 (n+1)) (RadialSphere W) ℝ k}
    {g : Plane n → RadialSphere W} (h : α (g z) = β (g z)) :
    parameterPull g α z = parameterPull g β z := by
  ext v
  unfold parameterPull
  erw [mpullback_apply,mpullback_apply,h]

set_option maxHeartbeats 700000 in
theorem pull_faithful {α β : RoughForm (𝓡 (n+1)) (RadialSphere W) ℝ k}
    (h : parameterPull (ψ o u) α z = parameterPull (ψ o u) β z) :
    α (ψ o u z) = β (ψ o u z) := by
  let w := ψ o u z
  have hh : 0 < ⟪(u : W),(w : W)⟫ := pole_positive o u z
  have hσw : σ o u w = z := σ_ψ o u z
  have he : ψ o u ∘ σ o u =ᶠ[𝓝 w] id := by
    have ho : IsOpen {v : sphere (0 : W) 1 | 0 < ⟪(u : W),(v : W)⟫} :=
      isOpen_lt continuous_const (continuous_const.inner continuous_subtype_val)
    filter_upwards [ho.mem_nhds (x := w) hh] with v hv using ψ_σ o u hv
  have hψ := (ψ_smooth o u (σ o u w)).mdifferentiableAt (by norm_num)
  have hσ := (σ_smooth o u hh).mdifferentiableAt (by norm_num)
  have hx (a : RoughForm (𝓡 (n+1)) (RadialSphere W) ℝ k) :=
    mpullback_comp_at hσ hψ a
  have hy (a : RoughForm (𝓡 (n+1)) (RadialSphere W) ℝ k) :
      a w = mpullback (𝓡 (n+1)) 𝓘(ℝ, Plane n) (σ o u)
        (mpullback 𝓘(ℝ, Plane n) (𝓡 (n+1)) (ψ o u) a) w := by
    rw [← hx,he.mpullback_eq (I := 𝓡 (n+1)) (I' := 𝓡 (n+1)) a,mpullback_id]
  have ha : mpullback 𝓘(ℝ, Plane n) (𝓡 (n+1)) (ψ o u) α (σ o u w) =
      mpullback 𝓘(ℝ, Plane n) (𝓡 (n+1)) (ψ o u) β (σ o u w) := by
    rw [hσw]
    exact h
  rw [hy α,hy β]
  ext v
  rw [mpullback_apply,ha]
  conv_rhs => rw [mpullback_apply]

theorem center_faithful {α β : RoughForm (𝓡 (n+1)) (RadialSphere W) ℝ k}
    (h : center o α u = center o β u) : α u = β u := by
  have he := pull_faithful (o := o) (u := u) (z := 0) h
  rwa [ψ_zero] at he

theorem HasD.pull {a : fields W n k} {da : fields W n (k+1)}
    (h : HasD o F t a da) {g : Plane n → RadialSphere W}
    (hg : ContMDiffAt 𝓘(ℝ, Plane n) (𝓡 (n+1)) ∞ g z) (hz : t < onSphere F (g z)) :
    parameterPull g da.val z = extDeriv (parameterPull g a.val) z := by
  have he : da.val (g z) = mextDeriv a.val (g z) := by
    apply center_faithful (o := o)
    have hψ := (ψ_smooth o (g z) 0).of_le (m := 2) (by norm_num)
    have hm := mpullback_mextDeriv_at hψ ((a.prop.of_le (m := 1) (by norm_num)).contMDiff _)
    rw [mextDeriv_eq_extDeriv] at hm
    exact (h _ hz).symm.trans hm.symm
  rw [pull_same_value he]
  have hm := mpullback_mextDeriv_at (hg.of_le (m := 2) (by simp))
    ((a.prop.of_le (m := 1) (by norm_num)).contMDiff _)
  rw [mextDeriv_eq_extDeriv] at hm
  exact hm

include hF hB ht in
theorem HasTrace.pull {a : fields W n (k+1)} {da : fields W n k}
    (h : HasTrace o F B t a da) {x : Plane n} (hx : t < onSphere F (ψ o u x)) :
    parameterPull (ψ o u) da.val x =
      metricTrace (Fitted.basis n) (F ∘ lift o u) (B ∘ lift o u) (parameterPull (ψ o u) a.val) x := by
  let v := ψ o u x
  let D := chart o u hF hB
  let J := chart o v hF hB
  have hd : v ∈ D.U := ⟨ht.trans hx,pole_positive o u x⟩
  have hj : v ∈ J.U := mem_center o v hF hB (ht.trans hx)
  have hm := (J.pull_traceField a.val hj).self_of_nhds
  have he : da.val v = J.traceField a.val v := by
    apply center_faithful (o := o)
    have h₀ : J.σ v = 0 := σ_self o v
    rw [h₀] at hm
    exact (h _ hx).symm.trans hm.symm
  have hv := he.trans (J.traceField_eq D a.prop hj hd (compatible o v hF hB u v hj hd))
  have hp := (D.pull_traceField a.val hd).self_of_nhds
  rw [show D.σ v = x from σ_ψ o u x] at hp
  exact (pull_same_value (g := ψ o u) (z := x) hv).trans hp

end

end Dar.Forms.Projective.Pole
