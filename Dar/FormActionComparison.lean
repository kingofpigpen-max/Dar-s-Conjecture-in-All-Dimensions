module

public import Dar.FormComparison

@[expose] public section

/-!
# Uniform comparison on the superlevel

The pointwise comparison is independent of the form. Compactness
of the closed superlevel gives a neighbourhood of each parameter
where all smooth competitors satisfy the same integral inequality.
-/

open TauCeti Module Metric Bundle Filter Set MeasureTheory
open scoped Manifold ContDiff RealInnerProductSpace Topology

namespace Dar.Forms.Projective.Pole

noncomputable section

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {n k : ℕ} [Fact (finrank ℝ W = n+1+1)] (o : Orientation ℝ W (Fin (n+1+1)))
  {H Z : W → ℝ} {p t c : ℝ} {α : RoughForm (𝓡 (n+1)) (sphere (0 : W) 1) ℝ (k+1)}

theorem energy_comparison (hH : Support H) (hZ : Support Z) (hp : p ∈ Icc (0 : ℝ) 1)
    (ht : 0 < t) (hc : 1 < c) :
    ∀ᶠ s : ℝ in 𝓝 p, ∀ v, t ≤ onSphere (Z-H) v →
    ∀ α : RoughForm (𝓡 (n+1)) (sphere (0 : W) 1) ℝ (k+1),
      energy o H Z α v p ≤ c * energy o H Z α v s := by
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
  have hm := local_comparison (k := k+1) (EuclideanSpace.basisFun (Fin (n+1)) ℝ)
    hc (joint o u hH hZ (p,σ o u u)) hd (lift_pos o u hs _)
  have hu' : 0 < onSphere (Z-H) u := ht.trans_le hu
  filter_upwards [hσ.eventually hm,
    (continuousAt_snd (p := (p,u))).eventually
      (((isOpen_lt continuous_const hf).inter ho).eventually_mem ⟨hu',hh⟩)] with q hq hv
  intro α
  rw [local_energy o hH hZ u q.2 hv.1 hv.2,local_energy o hH hZ u q.2 hv.1 hv.2]
  have hpos : 0 < ((Z-H) ∘ lift o u) (σ o u q.2) := by
    rw [Function.comp_apply,lift_homogeneous o u (hH.difference hZ).homogeneous,ψ_σ o u hv.2]
    exact mul_pos (radius_pos o u _) hv.1
  unfold localEnergy
  rw [mul_left_comm c]
  apply mul_le_mul_of_nonneg_left _ (pow_pos (radius_pos o u _) _).le
  rw [mul_left_comm c]
  exact mul_le_mul_of_nonneg_left (hq _) (pow_pos hpos _).le

variable [MeasurableSpace W] [BorelSpace W]

theorem energy_integrable (hH : Support H) (hZ : Support Z) (hp : p ∈ Icc (0 : ℝ) 1)
    (ht : 0 < t) (hα : IsSmoothForm (𝓡 (n+1)) 2 α) :
    IntegrableOn (fun v => energy o H Z α v p)
      {v | t < onSphere (Z-H) v} (roundMeasure W n) := by
  let _ : IsContMDiffRiemannianBundle (𝓡 (n+1)) 0 (EuclideanSpace ℝ (Fin (n+1)))
      (fun x : sphere (0 : W) 1 => TangentSpace (𝓡 (n+1)) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  have hf := ((hH.difference hZ).onSphere_smooth (n := n)).continuous
  have hK := (isClosed_le (continuous_const (y := t)) hf).isCompact
  have he : ContinuousOn (fun v => energy o H Z α v p) {v | t ≤ onSphere (Z-H) v} := by
    intro v hv
    have hr := (energy_regular o hH hZ hp hα v (ht.trans_le hv)).self_of_nhds
    exact (hr.value.comp (f := fun x => (p,x)) (x := v)
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  exact (he.integrableOn_compact hK).mono_set fun _ hv => le_of_lt hv

theorem action_comparison (hH : Support H) (hZ : Support Z) (hp : p ∈ Icc (0 : ℝ) 1)
    (ht : 0 < t) (hc : 1 < c) :
    ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] p,
      ∀ α : RoughForm (𝓡 (n+1)) (sphere (0 : W) 1) ℝ (k+1), IsSmoothForm (𝓡 (n+1)) 2 α →
        actionIntegral o H Z t α p ≤ c * actionIntegral o H Z t α s := by
  have hf := ((hH.difference hZ).onSphere_smooth (n := n)).continuous
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (energy_comparison (k := k) o hH hZ hp ht hc)] with s hs he
  intro α hα
  unfold actionIntegral
  rw [← integral_const_mul]
  exact setIntegral_mono_on (energy_integrable o hH hZ hp ht hα)
    ((energy_integrable o hH hZ hs ht hα).const_mul c)
    (measurableSet_lt measurable_const hf.measurable) (fun v hv => he v (le_of_lt hv) α)

end

end Dar.Forms.Projective.Pole
