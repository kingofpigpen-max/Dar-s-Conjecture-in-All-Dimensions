module

public import Dar.FormHilbert

@[expose] public section

/-!
# Comparison between any two Hilbert norms

To compare the metrics at two arbitrary points of the path, first
multiply one of the energies by a real number close to zero. At
zero the comparison is strict on the unit sphere of forms. Two
applications of compactness give a common positive multiplier.
-/

open TauCeti Module Metric Bundle Filter Set MeasureTheory
open NormedSpace (normalize norm_smul_normalize norm_normalize)
open scoped Manifold ContDiff RealInnerProductSpace Topology

namespace Dar.Forms.Projective

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n k : ℕ} (b : OrthonormalBasis (Fin (n+1)) ℝ V)

theorem local_metric_comparison {B : ℝ → V → ℝ} {p s : ℝ} {x : V}
    (hB : ∀ q, ContDiffAt ℝ 3 (Function.uncurry B) q)
    (h : ContDiffAt ℝ 2 (B p) x)
    (hp : ∀ v : V, v ≠ 0 → 0 < ⟪hessian (B p) x v,v⟫)
    (hs : ∀ v : V, v ≠ 0 → 0 < ⟪hessian (B s) x v,v⟫) :
    ∀ᶠ q : ℝ × V in 𝓝 (0,x), ∀ φ : Form V k,
      q.1 * quadratic b B q.2 φ s ≤ quadratic b B q.2 φ p := by
  have hu : ∀ᶠ q : ℝ × V in 𝓝 (0,x), ∀ φ ∈ sphere (0 : Form V k) 1,
      q.1 * quadratic b B q.2 φ s < quadratic b B q.2 φ p := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro φ hφ
    have hφ' : φ ≠ 0 := by
      intro he
      rw [he,mem_sphere_zero_iff_norm,norm_zero] at hφ
      exact zero_ne_one hφ
    have ht (r : ℝ) (hr : ∀ v : V, v ≠ 0 → 0 < ⟪hessian (B r) x v,v⟫) :
        ContinuousAt (fun z : (ℝ × V) × Form V k => quadratic b B z.1.2 z.2 r) ((0,x),φ) :=
      (quadratic_regular b (hB (r,x)) hr φ).value.comp
        (f := fun z : (ℝ × V) × Form V k => (r,z.1.2,z.2)) (x := ((0,x),φ)) (by fun_prop)
    have h₁ : ContinuousAt (fun z : (ℝ × V) × Form V k => z.1.1) ((0,x),φ) := by fun_prop
    apply (h₁.mul (ht s hs)).eventually_lt (ht p hp)
    simp only [Pi.mul_apply,zero_mul]
    exact pair_positive b h hp hφ'
  filter_upwards [hu] with q hq
  intro φ
  by_cases hφ : φ = 0
  · simp [hφ,quadratic,weightedPair]
  have hn := hq (normalize φ) (mem_sphere_zero_iff_norm.mpr (norm_normalize hφ))
  have hw := mul_le_mul_of_nonneg_left hn.le (sq_nonneg ‖φ‖)
  rw [mul_left_comm _ q.1,← congrFun (quadratic_scale b B q.2 (normalize φ) ‖φ‖) s,
    ← congrFun (quadratic_scale b B q.2 (normalize φ) ‖φ‖) p,norm_smul_normalize] at hw
  exact hw

namespace Pole

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [Fact (finrank ℝ W = n+1+1)] (o : Orientation ℝ W (Fin (n+1+1))) {H Z : W → ℝ} {p s t : ℝ}

theorem energy_dominated (hH : Support H) (hZ : Support Z)
    (hp : p ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) (ht : 0 < t) :
    ∀ᶠ c : ℝ in 𝓝 0, ∀ v, t ≤ onSphere (Z-H) v →
    ∀ α : RoughForm (𝓡 (n+1)) (sphere (0 : W) 1) ℝ (k+1),
      c * energy o H Z α v s ≤ energy o H Z α v p := by
  have hf := ((hH.difference hZ).onSphere_smooth (n := n)).continuous
  have hK := (isClosed_le (continuous_const (y := t)) hf).isCompact
  apply hK.eventually_forall_of_forall_eventually
  intro u hu
  have hh : 0 < ⟪(u : W),(u : W)⟫ := by
    rw [real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere,one_pow]
    norm_num
  have ho : IsOpen {v : sphere (0 : W) 1 | 0 < ⟪(u : W),(v : W)⟫} :=
    isOpen_lt continuous_const (continuous_const.inner continuous_subtype_val)
  have hσ : ContinuousAt (fun q : ℝ × sphere (0 : W) 1 => (q.1,σ o u q.2)) (0,u) :=
    continuousAt_fst.prodMk ((σ_smooth o u hh).continuousAt.comp
      (f := Prod.snd) (x := ((0 : ℝ),u)) continuousAt_snd)
  have hd : ContDiffAt ℝ 2 ((H + p • (Z-H)) ∘ lift o u) (σ o u u) :=
    (((hH.segment hZ hp).smooth _ (lift_ne o u _)).of_le (by norm_num)).comp _
      ((lift_smooth o u).contDiffAt.of_le (by norm_num))
  have hm := local_metric_comparison (k := k+1) (EuclideanSpace.basisFun (Fin (n+1)) ℝ)
    (joint o u hH hZ) hd (lift_pos o u (hH.segment hZ hp) _) (lift_pos o u (hH.segment hZ hs) _)
  have hu' : 0 < onSphere (Z-H) u := ht.trans_le hu
  filter_upwards [hσ.eventually hm,
    (continuousAt_snd (p := ((0 : ℝ),u))).eventually
      (((isOpen_lt continuous_const hf).inter ho).eventually_mem ⟨hu',hh⟩)] with q hq hv
  intro α
  rw [local_energy o hH hZ u q.2 hv.1 hv.2,local_energy o hH hZ u q.2 hv.1 hv.2]
  have hpos : 0 < ((Z-H) ∘ lift o u) (σ o u q.2) := by
    rw [Function.comp_apply,lift_homogeneous o u (hH.difference hZ).homogeneous,ψ_σ o u hv.2]
    exact mul_pos (radius_pos o u _) hv.1
  unfold localEnergy
  rw [mul_left_comm q.1]
  apply mul_le_mul_of_nonneg_left _ (pow_pos (radius_pos o u _) _).le
  rw [mul_left_comm q.1]
  exact mul_le_mul_of_nonneg_left (hq _) (pow_pos hpos _).le

variable [MeasurableSpace W] [BorelSpace W]

theorem action_dominated (hH : Support H) (hZ : Support Z)
    (hp : p ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) (ht : 0 < t) :
    ∃ c : ℝ, 0 < c ∧ ∀ a : sections W n k,
      actionIntegral o H Z t a.val s ≤ c * actionIntegral o H Z t a.val p := by
  have he := (energy_dominated (k := k) o hH hZ hp hs ht).filter_mono
    (nhdsWithin_le_nhds (s := Ioi 0))
  obtain ⟨c,hc,hc'⟩ := (he.and (show ∀ᶠ c : ℝ in 𝓝[>] 0, 0 < c from self_mem_nhdsWithin)).exists
  refine ⟨c⁻¹,inv_pos.mpr hc',fun a => ?_⟩
  have hf := ((hH.difference hZ).onSphere_smooth (n := n)).continuous
  unfold actionIntegral
  rw [le_inv_mul_iff₀ hc',← integral_const_mul]
  exact setIntegral_mono_on ((energy_integrable o hH hZ hs ht (α := a.val) a.prop).const_mul c)
    (energy_integrable o hH hZ hp ht a.prop)
    (measurableSet_lt measurable_const hf.measurable) (fun v hv => hc v (le_of_lt hv) a.val)

end Pole

end

end Dar.Forms.Projective
