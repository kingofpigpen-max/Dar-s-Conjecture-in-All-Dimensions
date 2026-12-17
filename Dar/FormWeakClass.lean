module

public import Dar.FormMetricTransfer
public import Dar.FormAtlas

@[expose] public section

/-!
# From a weak solution to an approximating sequence

The graph contains the two first-order operators on smooth forms
with the absolute boundary condition. Orthogonal projection solves
the adjoint test equations. The graph approximation theorem then
produces smooth sections converging in the integral norm, with both
residuals converging to zero.
-/

open TauCeti Module Metric Bundle Filter Set MeasureTheory
open scoped Manifold ContDiff RealInnerProductSpace Topology

namespace Dar.Forms.Projective.Pole

noncomputable section

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] {n k : ℕ} [Fact (finrank ℝ W = n+1+1)]
  (o : Orientation ℝ W (Fin (n+1+1))) {H Z : W → ℝ} {p t : ℝ}

def classInfimum (H Z : W → ℝ) (t : ℝ) (a : sections W n k) (S : Submodule ℝ (sections W n k)) :
    ℝ → ℝ :=
  leastEnergy (fun s (b : S) => actionIntegral o H Z t (a+b.val).val s)

variable (hH : Support H) (hZ : Support Z) (ht : 0 < t) (hp : p ∈ Icc (0 : ℝ) 1)
  (a : sections W n k) (S : Submodule ℝ (sections W n k))

abbrev energyHilbert (k : ℕ) (hH : Support H) (hZ : Support Z)
    (ht : 0 < t) (hp : p ∈ Icc (0 : ℝ) 1) := (integralSpace o k hH hZ hp ht).Space

structure GraphData (hH : Support H) (hZ : Support Z) (ht : 0 < t)
    (hp : p ∈ Icc (0 : ℝ) 1) (a : sections W n k) (S : Submodule ℝ (sections W n k))
    (G : Type*) [NormedAddCommGroup G] [InnerProductSpace ℝ G] where
  system : FirstOrder (energyHilbert o k hH hZ ht hp) G
  smoothing : system.Smoothing
  adjoint :
    let D := integralSpace o k hH hZ hp ht
    ∀ y ∈ system.test, ∃ d ∈ S, ∀ b ∈ insert a (S : Set (sections W n k)),
      ⟪D.embed b,system.adj y⟫ = ⟪D.embed b,D.embed d⟫
  realize :
    let D := integralSpace o k hH hZ hp ht
    ∀ z ∈ system.graph, ∃ (b : sections W n k) (R : sphere (0 : W) 1 → ℝ),
      D.embed b = z.1 ∧ Absolute o H Z p t b.val ∧ Residual o H Z p t b.val R ∧
      IntegrableOn R {u | t < onSphere (Z-H) u} (roundMeasure W n) ∧
      (∫ u in {u | t < onSphere (Z-H) u}, R u ∂(roundMeasure W n)) = ‖z.2‖^2

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

set_option maxHeartbeats 950000 in
theorem approximation_of_graph (D : GraphData o hH hZ ht hp a S G) :
    Nonempty (Approximation o H Z k t p (classInfimum o H Z t a S)) := by
  let X := integralSpace o k hH hZ hp ht
  let L : ℝ → X.Space ≃L[ℝ] X.Space := fun _ => .refl ℝ _
  have hc : D.system.ClosedClass (X.perturbations S) (X.embed a) L 0 := by
    intro y hy
    have hAdj : ∀ y ∈ D.system.test, ∃ d ∈ S, ∀ b ∈ insert a (S : Set (sections W n k)),
        ⟪X.embed b,D.system.adj y⟫ = ⟪X.embed b,X.embed d⟫ := D.adjoint
    obtain ⟨d,hd,he⟩ := hAdj y hy
    refine ⟨X.embed d,⟨d,hd,rfl⟩,?_⟩
    intro x hx
    rcases hx with rfl | ⟨b,hb,rfl⟩
    · exact he _ (mem_insert a _)
    · exact he b (mem_insert_of_mem _ hb)
  obtain ⟨b,hb,ho⟩ := X.weak_minimizer S a
  have hw := D.system.weak_equation (X.perturbations S) (X.embed a) L hc b
    (by rintro _ ⟨d,hd,rfl⟩; exact ho d hd)
  obtain ⟨v,hv,h₀,h₁⟩ := D.system.approximation D.smoothing hw
  choose β R hβ ha hr hi he using fun i => D.realize (v i) (hv i)
  refine ⟨⟨fun i => (β i).val,fun i => (β i).prop,ha,R,hr,hi,?_,?_,?_⟩⟩
  · simp_rw [he]
    simpa using h₁.norm.pow 2
  · have hlim := h₀.norm.pow 2
    have hact (i : ℕ) : ‖(v i).1‖ ^ 2 = actionIntegral o H Z t (β i).val p := by
      rw [← hβ i]
      exact X.action _
    simp_rw [hact,hb] at hlim
    exact hlim
  · intro s hs
    obtain ⟨g,hg,hg'⟩ := action_transfer (k := k) o hH hZ hp ht hs
    have hbb : BddBelow (range (fun d : S => actionIntegral o H Z t (a+d.val).val s)) := by
      refine ⟨0,?_⟩
      rintro _ ⟨d,rfl⟩
      exact action_nonneg o hH hZ hs ht
    refine ⟨_,X.closure_lower S a hg hg' b hbb,?_⟩
    have hlim := (hg.tendsto _).comp h₀
    refine hlim.congr' (Eventually.of_forall fun i => ?_)
    simp only [Function.comp_apply,← hβ i,hg']

variable [NeZero n]

theorem antitone_of_graph (hH : Support H) (hZ : Support Z)
    (hr : ∀ u, onSphere (Z-H) u = 0 → mfderiv (𝓡 (n+1)) 𝓘(ℝ, ℝ) (onSphere (Z-H)) u ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ ht : 0 < t,
    ∀ (a : sections W n k) (S : Submodule ℝ (sections W n k)),
      (∀ p (hp : p ∈ Icc (0 : ℝ) 1), Nonempty (GraphData o hH hZ ht hp a S G)) →
      AntitoneOn (classInfimum o H Z t a S) (Icc 0 1) := by
  filter_upwards [antitone_of_approximation (k := k) o hH hZ hr] with t he
  intro ht a S h
  apply he ht S (fun b => (a+b.val).val) (fun b => (a+b.val).prop)
  intro p hp
  obtain ⟨D⟩ := h p hp
  exact approximation_of_graph o hH hZ ht hp a S D

end

end Dar.Forms.Projective.Pole
