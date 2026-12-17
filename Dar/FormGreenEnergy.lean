module

public import Dar.FormGreenIntegrated
public import Dar.FormWeakClass

@[expose] public section

/-!
# The metric pairings in adjacent degrees

The moving frames at the poles need not be continuous. We compute
each pairing instead in one fixed neighborhood and obtain the
continuity and integrability required for Hilbert completion. These
statements apply also to the scalar part of the first-order system.
-/

open Module Metric Set Filter TauCeti Bundle MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Dar.Forms.Projective

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {n k : ℕ}

theorem Fractional.pair_transform {F H G B r : V → ℝ} {g : V → V} {x : V}
    (b : OrthonormalBasis (Fin (n+1)) ℝ V) (h : Fractional r g x)
    (hd : (components b (fderiv ℝ g x)).det = (r x ^ (n+2))⁻¹)
    (hG : G =ᶠ[𝓝 x] r • (F ∘ g)) (hH : ContDiffAt ℝ 2 H (g x))
    (hB : B =ᶠ[𝓝 x] r • (H ∘ g)) (φ ξ : Form V k) :
    chartPair b G B (φ.compContinuousLinearMap (fderiv ℝ g x))
        (ξ.compContinuousLinearMap (fderiv ℝ g x)) x =
      (components b (fderiv ℝ g x)).det * chartPair b F H φ ξ (g x) := by
  have hn : (components b (fderiv ℝ g x)).det ≠ 0 := by
    rw [hd]; exact inv_ne_zero (pow_ne_zero _ h.positive.ne')
  rw [chartPair,chartPair,h.tensor_transform hG hH hB,
    weightedPair_pullback b (invertible_of_component_det b hn),density_transform b hG hd,
    sq,mul_assoc,mul_div_mul_left _ _ hn,mul_div_assoc]

namespace Pole

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [Fact (finrank ℝ W = n+1+1)] (o : Orientation ℝ W (Fin (n+1+1)))
  {F B : W → ℝ} {t : ℝ} {u : sphere (0 : W) 1}
  {β γ : RoughForm (𝓡 (n+1)) (sphere (0 : W) 1) ℝ k}

def fieldPair (F B : W → ℝ) (β γ : RoughForm (𝓡 (n+1)) (sphere (0 : W) 1) ℝ k)
    (u : sphere (0 : W) 1) : ℝ :=
  centerPair o F B u (center o β u) (center o γ u)

def chartFields (D : SphereSection W n)
    (β γ : RoughForm (𝓡 (n+1)) (sphere (0 : W) 1) ℝ k) (x : Plane n) : ℝ :=
  chartPair D.P.b D.P.F D.P.B (parameterPull D.P.ψ β x) (parameterPull D.P.ψ γ x) x

omit [FiniteDimensional ℝ W] in
theorem fields_transform {D J : SphereSection W n} (hd : u ∈ D.U) (hj : u ∈ J.U)
    (hc : D.Compatible J u) :
    chartFields D β γ (D.σ u) =
      (components D.P.b (fderiv ℝ (J.σ ∘ D.P.ψ) (D.σ u))).det * chartFields J β γ (J.σ u) := by
  obtain ⟨hb,r,hr,hdg,hF,hB⟩ := hc
  let g := J.σ ∘ D.P.ψ
  have he : g (D.σ u) = J.σ u := by simp only [g,Function.comp_apply,D.right u hd]
  have hs : ContDiffAt ℝ 2 J.P.B (g (D.σ u)) :=
    he.symm ▸ (J.support u hj).of_le (by norm_num)
  have ht := hr.pair_transform D.P.b hdg hF hs hB
    (parameterPull J.P.ψ β (g (D.σ u))) (parameterPull J.P.ψ γ (g (D.σ u)))
  have hβ := (D.pull_transition J hj hd β).self_of_nhds
  have hγ := (D.pull_transition J hj hd γ).self_of_nhds
  dsimp only at hβ hγ
  unfold chartFields
  rw [hβ,hγ,← he,← hb]
  exact ht

theorem fieldPair_local (hF : Defining F) (hB : Support B) {v : sphere (0 : W) 1}
    (hv : 0 < onSphere F v) (hu : 0 < ⟪(u : W),(v : W)⟫) :
    fieldPair o F B β γ v = radius o u (σ o u v) ^ (n+2) *
      chartFields (chart o u hF hB) β γ (σ o u v) := by
  let D := chart o v hF hB
  let J := chart o u hF hB
  have hd : v ∈ D.U := mem_center o v hF hB hv
  have hj : v ∈ J.U := ⟨hv,hu⟩
  have he := fields_transform (β := β) (γ := γ) hd hj (compatible o v hF hB u v hd hj)
  have hm := parameterJacobian_transition o (D := D) (J := J) rfl hd hj
  have h₀ : D.σ v = 0 := σ_self o v
  have h₁ : (J.σ ∘ D.P.ψ) (D.σ v) = J.σ v := by rw [Function.comp_apply,D.right v hd]
  have hjd : D.P.jacobian o.sphereOrientation (D.σ v) = 1 := by
    rw [h₀]
    exact jacobian_zero o v hF hB
  have hjj : J.P.jacobian o.sphereOrientation (J.σ v) = (radius o u (σ o u v) ^ (n+2))⁻¹ :=
    (radial o u hF hB).jacobian _
  rw [hjd,h₁,hjj,← div_eq_mul_inv,eq_div_iff (pow_ne_zero _ (radius_pos o u _).ne'),
    one_mul] at hm
  rw [← hm,h₀] at he
  exact he

theorem fieldPair_continuousAt (hF : Defining F) (hB : Support B)
    (hβ : IsSmoothForm (𝓡 (n+1)) 2 β) (hγ : IsSmoothForm (𝓡 (n+1)) 2 γ)
    (hu : 0 < onSphere F u) : ContinuousAt (fieldPair o F B β γ) u := by
  let D := chart o u hF hB
  have hm : u ∈ D.U := mem_center o u hF hB hu
  have hd := (D.defining u hm).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hp := D.positive u hm
  have hs := D.support u hm
  obtain ⟨A,hg⟩ := exists_normalized (hs.of_le (by norm_num)) (D.metric_pos hm)
  have hi := tensor_invertible (normalized_invertible hg) hg
  have hc := pair_regular D.P.b (tensor_regular hd hp.ne' hs) hi
    ((D.all_contDiff hβ).contDiffAt.of_le (by norm_num))
    ((D.all_contDiff hγ).contDiffAt.of_le (by norm_num))
  have hk : ContinuousAt (chartFields D β γ) (D.σ u) := by
    unfold chartFields chartPair
    simp only [density,div_inv_eq_mul]
    exact hc.continuousAt.mul (hd.continuousAt.pow _)
  have he : ContinuousAt (fun x => radius o u x ^ (n+2) * chartFields D β γ x) (D.σ u) :=
    ((radius_smooth o u).continuous.continuousAt.pow _).mul hk
  apply (he.comp (D.smooth u hm).continuousAt).congr_of_eventuallyEq
  filter_upwards [D.isOpen.mem_nhds hm] with v hv
  exact fieldPair_local o hF hB hv.1 hv.2

theorem center_nonneg (hF : Defining F) (hB : Support B) (hu : 0 < onSphere F u)
    (a : Form (Plane n) k) : 0 ≤ centerPair o F B u a a := by
  obtain ⟨A,hg⟩ := center_frame o hF hB hu
  have hp : 0 < (F ∘ lift o u) 0 := by
    simpa only [Function.comp_apply,lift,map_zero,add_zero,onSphere] using hu
  rw [centerPair,chartPair_frame _ hg]
  exact mul_nonneg (chartWeight_pos _ hp hg).le (alternatingFormInner_self_nonneg _)

variable [MeasurableSpace W] [BorelSpace W]

theorem fieldPair_integrable (hF : Defining F) (hB : Support B) (ht : 0 < t)
    (hβ : IsSmoothForm (𝓡 (n+1)) 2 β) (hγ : IsSmoothForm (𝓡 (n+1)) 2 γ) :
    IntegrableOn (fieldPair o F B β γ) {u | t < onSphere F u} (roundMeasure W n) := by
  let _ : IsContMDiffRiemannianBundle (𝓡 (n+1)) 0 (EuclideanSpace ℝ (Fin (n+1)))
      (fun x : sphere (0 : W) 1 => TangentSpace (𝓡 (n+1)) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  have hf := (hF.onSphere_smooth (n := n)).continuous
  have hK := (isClosed_le (continuous_const (y := t)) hf).isCompact
  have hc : ContinuousOn (fieldPair o F B β γ) {u | t ≤ onSphere F u} := fun _ hu =>
    (fieldPair_continuousAt o hF hB hβ hγ (ht.trans_le hu)).continuousWithinAt
  exact (hc.integrableOn_compact hK).mono_set fun _ hu => le_of_lt hu

end Pole

end

end Dar.Forms.Projective
