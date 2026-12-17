module

public import Dar.FormSlopeComparison

@[expose] public section

/-!
# Uniform control of the derivative of the integral

The level is fixed. Compactness on its closure makes the error in
the first-order estimate uniform over the full space of smooth forms.
-/

open TauCeti Module Metric Bundle Filter Set MeasureTheory
open scoped Manifold ContDiff RealInnerProductSpace Topology

namespace Dar.Forms.Projective.Pole

noncomputable section

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {n k : ℕ} [Fact (finrank ℝ W = n+1+1)] (o : Orientation ℝ W (Fin (n+1+1)))
  {H Z : W → ℝ} {p t ε : ℝ} {α : RoughForm (𝓡 (n+1)) (sphere (0 : W) 1) ℝ (k+1)}

theorem slope_comparison (hH : Support H) (hZ : Support Z) (hp : p ∈ Icc (0 : ℝ) 1)
    (ht : 0 < t) (hε : 0 < ε) :
    ∀ᶠ s : ℝ in 𝓝 p, ∀ v, t ≤ onSphere (Z-H) v →
    ∀ α : RoughForm (𝓡 (n+1)) (sphere (0 : W) 1) ℝ (k+1),
      deriv (energy o H Z α v) s ≤ deriv (energy o H Z α v) p + ε * energy o H Z α v p := by
  have hf := ((hH.difference hZ).onSphere_smooth (n := n)).continuous
  have hK := (isClosed_le (continuous_const (y := t)) hf).isCompact
  apply hK.eventually_forall_of_forall_eventually
  intro u hu
  have hh : 0 < ⟪(u : W),(u : W)⟫ := by
    rw [real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere,one_pow]
    norm_num
  have ho : IsOpen {v : sphere (0 : W) 1 | 0 < ⟪(u : W),(v : W)⟫} :=
    isOpen_lt continuous_const (continuous_const.inner continuous_subtype_val)
  have hσ : ContinuousAt (fun q : ℝ × sphere (0 : W) 1 => (q.1,σ o u q.2)) (p,u) :=
    continuousAt_fst.prodMk ((σ_smooth o u hh).continuousAt.comp
      (f := Prod.snd) (x := (p,u)) continuousAt_snd)
  have hs := hH.segment hZ hp
  have hd : ContDiffAt ℝ 2 ((H + p • (Z-H)) ∘ lift o u) (σ o u u) :=
    ((hs.smooth _ (lift_ne o u _)).of_le (by norm_num)).comp _
      ((lift_smooth o u).contDiffAt.of_le (by norm_num))
  have hm := local_slope_comparison (k := k+1) (EuclideanSpace.basisFun (Fin (n+1)) ℝ)
    hε (joint o u hH hZ (p,σ o u u)) hd (lift_pos o u hs _)
  have hu' : 0 < onSphere (Z-H) u := ht.trans_le hu
  filter_upwards [hσ.eventually hm,
    (continuousAt_snd (p := (p,u))).eventually
      (((isOpen_lt continuous_const hf).inter ho).eventually_mem ⟨hu',hh⟩)] with q hq hv
  intro α
  let x := σ o u q.2
  let a := radius o u x ^ (n+2) * (((Z-H) ∘ lift o u) x ^ (k+2))
  let G := quadratic (EuclideanSpace.basisFun (Fin (n+1)) ℝ)
    (fun s : ℝ => (H + s • (Z-H)) ∘ lift o u) x (parameterPull (ψ o u) α x)
  have ha : 0 ≤ a := by
    have hz : 0 < ((Z-H) ∘ lift o u) x := by
      rw [Function.comp_apply,lift_homogeneous o u (hH.difference hZ).homogeneous]
      unfold x
      rw [ψ_σ o u hv.2]
      exact mul_pos (radius_pos o u _) hv.1
    exact mul_nonneg (pow_pos (radius_pos o u x) _).le (pow_pos hz _).le
  have he : energy o H Z α q.2 = fun s => a * G s := by
    funext s
    rw [local_energy o hH hZ u q.2 hv.1 hv.2,localEnergy,← mul_assoc]
    rfl
  rw [he,deriv_const_mul_field,deriv_const_mul_field,mul_left_comm ε,← mul_add]
  exact mul_le_mul_of_nonneg_left (hq _) ha

variable [MeasurableSpace W] [BorelSpace W]

theorem action_slope_comparison (hH : Support H) (hZ : Support Z) (hp : p ∈ Icc (0 : ℝ) 1)
    (ht : 0 < t) (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] p,
      ∀ α : RoughForm (𝓡 (n+1)) (sphere (0 : W) 1) ℝ (k+1), IsSmoothForm (𝓡 (n+1)) 2 α →
        deriv (actionIntegral o H Z t α) s ≤ deriv (actionIntegral o H Z t α) p +
          ε * actionIntegral o H Z t α p := by
  have hf := ((hH.difference hZ).onSphere_smooth (n := n)).continuous
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (slope_comparison (k := k) o hH hZ hp ht hε)] with s hs he
  intro α hα
  obtain ⟨hi,hd⟩ := first_variation o hH hZ hp ht hα
  obtain ⟨hj,he'⟩ := first_variation o hH hZ hs ht hα
  have h := setIntegral_mono_on hj (hi.add ((energy_integrable o hH hZ hp ht hα).const_mul ε))
    (measurableSet_lt measurable_const hf.measurable)
    (fun v hv => he v (le_of_lt hv) α)
  simp only [Pi.add_apply] at h
  rw [integral_add hi ((energy_integrable o hH hZ hp ht hα).const_mul ε),
    integral_const_mul] at h
  rw [hd.deriv,he'.deriv]
  exact h

end

end Dar.Forms.Projective.Pole
