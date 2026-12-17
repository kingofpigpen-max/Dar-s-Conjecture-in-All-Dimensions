module

public import Dar.PrekopaLimit

@[expose] public section

/-!
# Matrix Prékopa on bounded open convex domains

The positivity and block curvature conditions are imposed in the
interior alone. We assume integrability on the three fibers in
the comparison. No boundary values of the weight are prescribed.
-/

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace

namespace Dar.Prekopa

variable {E X Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ E] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y] {O : Set (X × Y)} {g : X × Y → Operator E}
  {D : X × Y → First (X × Y) E} {H : X × Y → Second (X × Y) E}

def fiber (O : Set (X × Y)) (x : X) := {t | (x,t) ∈ O}

noncomputable def marginal (O : Set (X × Y)) (g : X × Y → Operator E) (x : X) :=
  ∫ t in fiber O x, g (x,t)

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ E] [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem Interior.fiber_open (h : Interior O O g D H) (x : X) : IsOpen (fiber O x) :=
  h.isOpen.preimage (continuous_const.prodMk continuous_id)

omit [FiniteDimensional ℝ X] in
theorem Interior.marginal_definite (h : Interior O O g D H) {x : X}
    (hx : x ∈ Prod.fst '' O) (hi : IntegrableOn (fun t => g (x,t)) (fiber O x)) :
    Definite (marginal O g x) := by
  have ho := h.fiber_open x
  have hm := ho.measurableSet
  have hne : (fiber O x).Nonempty := by
    obtain ⟨⟨a,t⟩,ht,rfl⟩ := hx
    exact ⟨t,ht⟩
  intro v hv
  have he (t) (ht : t ∈ fiber O x) : 0 < ⟪v,g (x,t) v⟫ := by
    rw [real_inner_comm]
    exact (h.nakano _ ht).definite v hv
  have hL : IntegrableOn (fun t => g (x,t) v) (fiber O x) := (ContinuousLinearMap.apply ℝ E v).integrable_comp hi
  rw [marginal,ContinuousLinearMap.integral_apply hi,real_inner_comm,← integral_inner (𝕜 := ℝ) hL]
  have hnn : 0 ≤ᵐ[volume.restrict (fiber O x)] (fun t => ⟪v,g (x,t) v⟫) :=
    (ae_restrict_mem hm).mono fun t ht => (he t ht).le
  apply (integral_pos_iff_support_of_nonneg_ae hnn (hL.const_inner v)).mpr
  have hs : fiber O x ⊆ Function.support (fun t => ⟪v,g (x,t) v⟫) :=
    fun t ht => (he t ht).ne'
  apply lt_of_lt_of_le _ (measure_mono hs)
  rw [Measure.restrict_apply_self]
  exact ho.measure_pos _ hne

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ X] in
private theorem approximation_limit (h : Interior O O g D H)
    {S : ℕ → Set (X × Y)} {f : ℕ → X × Y → Operator E}
    (hw : ∀ i, Weight (S i) (f i))
    (hc : ∀ i z, ∃ c ∈ Icc (0:ℝ) 1, f i z = c • O.indicator g z)
    (he : ∀ z, ∀ᶠ i in atTop, f i z = O.indicator g z)
    {x : X} (hi : IntegrableOn (fun t => g (x,t)) (fiber O x)) :
    Tendsto (fun i => ∫ t, f i (x,t)) atTop (𝓝 (marginal O g x)) := by
  have hm := (h.fiber_open x).measurableSet
  have hi' : Integrable (fun t => O.indicator g (x,t)) :=
    (integrable_indicator_iff hm).mpr hi
  have hf : (∫ t, O.indicator g (x,t)) = marginal O g x :=
    integral_indicator (f := fun t => g (x,t)) hm
  rw [← hf]
  refine tendsto_integral_of_dominated_convergence (fun t => ‖O.indicator g (x,t)‖)
    (fun i => ((hw i).fiber_integrable x).aestronglyMeasurable)
    hi'.norm (fun i => ?_) ?_
  · filter_upwards with t
    obtain ⟨c,hc,he⟩ := hc i (x,t)
    rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg hc.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hc.2
  · filter_upwards with t
    exact tendsto_const_nhds.congr' ((he (x,t)).mono (fun _ h => h.symm))

theorem Interior.prekopa (h : Interior O O g D H) {x y : X}
    (hx : x ∈ Prod.fst '' O) (hy : y ∈ Prod.fst '' O) {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1)
    (h0 : IntegrableOn (fun t => g (x,t)) (fiber O x))
    (h1 : IntegrableOn (fun t => g (y,t)) (fiber O y))
    (ht : IntegrableOn (fun t => g ((1-p) • x+p • y,t)) (fiber O ((1-p) • x+p • y)))
    (v : E) :
    GeometricMean.mean p (fun z => ⟪marginal O g x z,z⟫) (fun z => ⟪marginal O g y z,z⟫) v ≤
      ⟪marginal O g ((1-p) • x+p • y) v,v⟫ := by
  obtain ⟨a,ha,hax⟩ := hx
  obtain ⟨b,hb,hby⟩ := hy
  let K : Set (X × Y) := {a,b}
  have hK : IsCompact K := (isCompact_singleton (x := b)).insert a
  have hko : K ⊆ O := insert_subset_iff.mpr ⟨ha,singleton_subset_iff.mpr hb⟩
  obtain ⟨S,f,hs,hc,he⟩ := h.exhaust hK (by exact ⟨a,by simp [K]⟩) hko
  have hw (i) := (hs i).2.2
  have hx' (i) : x ∈ Prod.fst '' S i := ⟨a,(hs i).1 (by simp [K]),hax⟩
  have hy' (i) : y ∈ Prod.fst '' S i := ⟨b,(hs i).1 (by simp [K]),hby⟩
  have hd (i) (z) (hz : z ∈ Prod.fst '' S i) : Definite (∫ t, f i (z,t)) := by
    obtain ⟨_,_,hr⟩ := (hw i).marginal
    exact (hr.nakano z hz).definite
  exact limit_comparison (h.marginal_definite ⟨_,ha,hax⟩ h0) (h.marginal_definite ⟨_,hb,hby⟩ h1)
    (approximation_limit h hw hc he h0) (approximation_limit h hw hc he h1)
    (approximation_limit h hw hc he ht) (fun i => hd i _ (hx' i)) (fun i => hd i _ (hy' i))
    hp v (fun i => (hw i).prekopa (hx' i) (hy' i) hp v)

end Dar.Prekopa
