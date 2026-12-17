module

public import Dar.FormGreenSphere

@[expose] public section

/-!
# Integration by parts for the spherical action

On every regular positive superlevel the round integral of the
Green density is zero when the upper form satisfies the absolute
condition. Applying the superlevel inequality to both signs of the
lower test form gives the equality.
-/

open Module Metric Set Filter TauCeti Bundle MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Dar.Forms.Projective.Pole

noncomputable section

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {n k : ℕ} [Fact (finrank ℝ W = n+1+1)] (o : Orientation ℝ W (Fin (n+1+1)))
  {F B : W → ℝ} {t : ℝ} {u : sphere (0 : W) 1}
  {β : RoughForm (𝓡 (n+1)) (sphere (0 : W) 1) ℝ k}
  {α : RoughForm (𝓡 (n+1)) (sphere (0 : W) 1) ℝ (k+1)}

omit [FiniteDimensional ℝ W] in
theorem centerPair_smul (r : ℝ) (a d : Form (Plane n) k) :
    centerPair o F B u (r • a) d = r * centerPair o F B u a d := by
  have he (L : Plane n →L[ℝ] Plane n) :
      (r • a).compContinuousLinearMap L = r • a.compContinuousLinearMap L := by
    ext z
    rfl
  simp only [centerPair,chartPair,weightedPair,he,map_smul,LinearMap.smul_apply,smul_eq_mul]
  ring

theorem centerPair_symm (hF : Defining F) (hB : Support B) (hu : 0 < onSphere F u)
    (a d : Form (Plane n) k) : centerPair o F B u a d = centerPair o F B u d a := by
  obtain ⟨A,hg⟩ := center_frame o hF hB hu
  rw [centerPair,centerPair,chartPair_frame _ hg,chartPair_frame _ hg,alternatingFormInner_comm]

omit [FiniteDimensional ℝ W] in
theorem green_smul (r : ℝ) :
    greenDensity o F B (r • β) α u = r * greenDensity o F B β α u := by
  have hp : parameterPull (ψ o u) (r • β) = r • parameterPull (ψ o u) β := by
    rw [parameterPull,parameterPull,mpullback_smul]
    rfl
  simp only [greenDensity,center,centerD,hp,Pi.smul_apply,extDeriv_smul,centerPair_smul,mul_add]

variable [MeasurableSpace W] [BorelSpace W] [NeZero n]

theorem green_nonpos (hF : Defining F) (hB : Support B) (ht : 0 < t)
    (hr : ∀ u, onSphere F u = t → mfderiv (𝓡 (n+1)) 𝓘(ℝ, ℝ) (onSphere F) u ≠ 0)
    (hβ : IsSmoothForm (𝓡 (n+1)) 2 β) (hα : IsSmoothForm (𝓡 (n+1)) 2 α)
    (ha : ∀ u, onSphere F u = t → (center o α u).curryLeft
      (levelNormal (B ∘ lift o u) (onSphere F ∘ ψ o u) 0) = 0) :
    IntegrableOn (greenDensity o F B β α) {u | t < onSphere F u} (roundMeasure W n) ∧
      (∫ u in {u | t < onSphere F u}, greenDensity o F B β α u ∂(roundMeasure W n)) ≤ 0 := by
  obtain ⟨Φ,hΦ,he⟩ := exists_green o hF hB ht hβ hα
  have hd := hF.onSphere_smooth (n := n)
  have hi := sphere_superlevel_stokes o hd hΦ hr fun u hu =>
    green_inward o hF hB ht he hu (hr u hu) (ha u hu)
  let _ : IsContMDiffRiemannianBundle (𝓡 (n+1)) 0 (EuclideanSpace ℝ (Fin (n+1)))
      (fun x : (sphere (0 : W) 1) => TangentSpace (𝓡 (n+1)) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  have hc : Continuous (exteriorCoefficient o.sphereOrientation Φ) :=
    continuous_coefficient o.sphereOrientation rfl hΦ.continuous_mextDeriv
  have hj : IntegrableOn (exteriorCoefficient o.sphereOrientation Φ)
      {u | t < onSphere F u} (roundMeasure W n) :=
    hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hm : MeasurableSet {u | t < onSphere F u} :=
    measurableSet_lt measurable_const hd.continuous.measurable
  have heq : exteriorCoefficient o.sphereOrientation Φ =ᵐ[(roundMeasure W n).restrict
      {u | t < onSphere F u}] greenDensity o F B β α := by
    filter_upwards [ae_restrict_mem hm] with u hu
    exact green_exterior o hF hB ht hβ hα hΦ he (le_of_lt hu)
  exact ⟨Integrable.congr hj heq,(integral_congr_ae heq).symm.trans_le hi⟩

theorem green_integral (hF : Defining F) (hB : Support B) (ht : 0 < t)
    (hr : ∀ u, onSphere F u = t → mfderiv (𝓡 (n+1)) 𝓘(ℝ, ℝ) (onSphere F) u ≠ 0)
    (hβ : IsSmoothForm (𝓡 (n+1)) 2 β) (hα : IsSmoothForm (𝓡 (n+1)) 2 α)
    (ha : ∀ u, onSphere F u = t → (center o α u).curryLeft
      (levelNormal (B ∘ lift o u) (onSphere F ∘ ψ o u) 0) = 0) :
    (∫ u in {u | t < onSphere F u}, greenDensity o F B β α u ∂(roundMeasure W n)) = 0 := by
  refine le_antisymm (green_nonpos o hF hB ht hr hβ hα ha).2 ?_
  have hi := (green_nonpos o hF hB ht hr (hβ.smul (-1)) hα ha).2
  simpa only [green_smul,neg_one_mul,integral_neg,neg_nonpos] using hi

variable {H Z : W → ℝ} {p : ℝ}

omit [MeasurableSpace W] [BorelSpace W] [NeZero n] in
theorem regular_of_good (hH : Support H) (hZ : Support Z) (hg : GoodLevel o H Z p u) :
    mfderiv (𝓡 (n+1)) 𝓘(ℝ, ℝ) (onSphere (Z-H)) u ≠ 0 := by
  obtain ⟨v,hv,hr,_⟩ := hg
  have hf := ((hH.difference hZ).onSphere_smooth (n := n)
    (ψ o v (σ o v u))).mdifferentiableAt (by norm_num)
  have hψ := (ψ_smooth o v (σ o v u)).mdifferentiableAt (by norm_num)
  intro hz
  apply hr
  ext w
  have he := mfderiv_comp_apply (σ o v u) hf hψ w
  rw [ψ_σ o v hv,hz,_root_.zero_apply,mfderiv_eq_fderiv] at he
  exact he

theorem green_on_path (hH : Support H) (hZ : Support Z) (hp : p ∈ Icc (0 : ℝ) 1)
    (ht : 0 < t) (hg : ∀ u, onSphere (Z-H) u = t → GoodLevel o H Z p u)
    (hβ : IsSmoothForm (𝓡 (n+1)) 2 β) (hα : IsSmoothForm (𝓡 (n+1)) 2 α)
    (ha : Absolute o H Z p t α) :
    (∫ u in {u | t < onSphere (Z-H) u},
      greenDensity o (Z-H) (H + p • (Z-H)) β α u ∂(roundMeasure W n)) = 0 :=
  green_integral o (hH.difference hZ) (hH.segment hZ hp) ht
    (fun _ hu => regular_of_good o hH hZ (hg _ hu)) hβ hα
    (fun u hu => ha u 0 (by rwa [ψ_zero]))

end

end Dar.Forms.Projective.Pole
