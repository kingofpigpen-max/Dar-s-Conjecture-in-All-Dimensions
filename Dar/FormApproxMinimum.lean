module

public import Dar.FormApproxEnvelope

@[expose] public section

/-!
# Monotonicity from the two residuals

The approximants obey the absolute boundary condition. Their
exterior derivatives and cotraces need only tend to zero in the
integrated squared norm. They need not be closed representatives
of the class used to define the infimum.
-/

open TauCeti Module Metric Bundle Filter Set MeasureTheory
open scoped Manifold ContDiff RealInnerProductSpace Topology

namespace Dar.Forms.Projective.Pole

noncomputable section

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {n k : ℕ} [Fact (finrank ℝ W = n+1+1)] (o : Orientation ℝ W (Fin (n+1+1)))
  {H Z : W → ℝ} {p t : ℝ} {α : RoughForm (𝓡 (n+1)) (sphere (0 : W) 1) ℝ (k+1)}

omit [FiniteDimensional ℝ W] in
theorem energy_nonneg (hH : Support H) (hZ : Support Z) (hp : p ∈ Icc (0 : ℝ) 1)
    (u : sphere (0 : W) 1) (hu : 0 < onSphere (Z-H) u) : 0 ≤ energy o H Z α u p := by
  have hs := hH.segment hZ hp
  have hd : ContDiffAt ℝ 2 ((H + p • (Z-H)) ∘ lift o u) 0 :=
    ((hs.smooth _ (lift_ne o u _)).of_le (by norm_num)).comp _
      ((lift_smooth o u).contDiffAt.of_le (by norm_num))
  apply mul_nonneg (pow_pos hu _).le
  by_cases he : parameterPull (ψ o u) α 0 = 0
  · simp [he,weightedPair]
  exact (pair_positive _ hd (lift_pos o u hs _) he).le

variable [MeasurableSpace W] [BorelSpace W]

theorem action_nonneg (hH : Support H) (hZ : Support Z) (hp : p ∈ Icc (0 : ℝ) 1)
    (ht : 0 < t) : 0 ≤ actionIntegral o H Z t α p := by
  have hf := ((hH.difference hZ).onSphere_smooth (n := n)).continuous
  exact setIntegral_nonneg (measurableSet_lt measurable_const hf.measurable)
    (fun u hu => energy_nonneg o hH hZ hp u (ht.trans hu))

theorem action_infimum_continuous {A : Type*} [Nonempty A]
    (hH : Support H) (hZ : Support Z) (ht : 0 < t)
    {β : A → RoughForm (𝓡 (n+1)) (sphere (0 : W) 1) ℝ (k+1)}
    (hβ : ∀ a, IsSmoothForm (𝓡 (n+1)) 2 (β a)) :
    ContinuousOn (leastEnergy (fun p a => actionIntegral o H Z t (β a) p)) (Icc 0 1) := by
  apply infimum_continuous
  · intro p hp
    refine ⟨0,?_⟩
    rintro _ ⟨a,rfl⟩
    exact action_nonneg o hH hZ hp ht
  · exact fun p hp a => (first_variation o hH hZ hp ht (hβ a)).2.continuousAt
  · intro p hp c hc
    filter_upwards [action_comparison (k := k) o hH hZ hp ht hc] with s hs
    exact fun a => hs _ (hβ a)

structure Approximation (H Z : W → ℝ) (k : ℕ) (t p : ℝ) (M : ℝ → ℝ) where
  form : ℕ → RoughForm (𝓡 (n+1)) (sphere (0 : W) 1) ℝ (k+1)
  smooth : ∀ i, IsSmoothForm (𝓡 (n+1)) 2 (form i)
  absolute : ∀ i, Absolute o H Z p t (form i)
  residual : ℕ → sphere (0 : W) 1 → ℝ
  expression : ∀ i, Residual o H Z p t (form i) (residual i)
  integrable : ∀ i, IntegrableOn (residual i) {u | t < onSphere (Z-H) u} (roundMeasure W n)
  small : Tendsto (fun i => ∫ u in {u | t < onSphere (Z-H) u},
    residual i u ∂(roundMeasure W n)) atTop (𝓝 0)
  contact : Tendsto (fun i => actionIntegral o H Z t (form i) p) atTop (𝓝 (M p))
  dominate : ∀ s ∈ Icc (0 : ℝ) 1, ∃ L : ℝ, M s ≤ L ∧
    Tendsto (fun i => actionIntegral o H Z t (form i) s) atTop (𝓝 L)

variable [NeZero n] {M : ℝ → ℝ}

def Approximation.test (hH : Support H) (hZ : Support Z) (hp : p ∈ Icc (0 : ℝ) 1)
    (ht : 0 < t) (hg : ∀ u, onSphere (Z-H) u = t → GoodLevel o H Z p u)
    (D : Approximation o H Z k t p M) : ApproximateContact M p where
  curve i := actionIntegral o H Z t (D.form i)
  diff i _ hs := (first_variation o hH hZ hs ht (D.smooth i)).2.differentiableAt
  contact := D.contact
  dominate := D.dominate
  error i := (∫ u in {u | t < onSphere (Z-H) u},
    D.residual i u ∂(roundMeasure W n)) / (k+1 : ℝ)
  small := by simpa using D.small.div_const (k+1 : ℝ)
  compare ε hε := by
    filter_upwards [action_slope_comparison (k := k) o hH hZ hp ht hε] with s hs
    intro i
    obtain ⟨hi,hd⟩ := first_variation o hH hZ hp ht (D.smooth i)
    refine (hs _ (D.smooth i)).trans (add_le_add_left ?_ _)
    rw [hd.deriv,le_div_iff₀' (by positivity)]
    exact level_estimate o hH hZ hp ht hg (D.smooth i) (D.absolute i)
      (D.expression i) (D.integrable i) hi

theorem antitone_of_approximation (hH : Support H) (hZ : Support Z)
    (hr : ∀ u, onSphere (Z-H) u = 0 → mfderiv (𝓡 (n+1)) 𝓘(ℝ, ℝ) (onSphere (Z-H)) u ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝 0, 0 < t →
    ∀ (A : Type*) [Nonempty A] (β : A → RoughForm (𝓡 (n+1)) (sphere (0 : W) 1) ℝ (k+1)),
      (∀ a, IsSmoothForm (𝓡 (n+1)) 2 (β a)) →
      (∀ p ∈ Icc (0 : ℝ) 1, Nonempty (Approximation o H Z k t p
        (leastEnergy fun q a => actionIntegral o H Z t (β a) q))) →
      AntitoneOn (leastEnergy (fun p a => actionIntegral o H Z t (β a) p)) (Icc 0 1) := by
  filter_upwards [good_levels o hH hZ hr] with t he
  intro ht A _ β hβ h
  apply antitone_of_approximate_contact (action_infimum_continuous o hH hZ ht hβ)
  intro p hp
  obtain ⟨D⟩ := h p hp
  exact ⟨D.test o hH hZ hp ht (he p hp)⟩

end

end Dar.Forms.Projective.Pole
