module

public import Dar.FormProjection
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

@[expose] public section

/-!
# Approximation in the graph of the first-order system

A uniform bound on the differentiated regularizations suffices.
The distributional equation gives convergence against smooth tests.
Testing a vector perpendicular to the smooth graph and then using
density puts the desired pair in the closure of the graph.
-/

open Set Filter Bundle TauCeti
open scoped RealInnerProductSpace Manifold ContDiff Topology

namespace Dar.Forms

noncomputable section

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- A smooth graph, its test functions, and the formal adjoint.
The second factor combines both differential equations. -/
structure FirstOrder (H G : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] where
  graph : Submodule ℝ (H × G)
  test : Set G
  dense : Dense test
  adj : G → H
  by_parts : ∀ p ∈ graph, ∀ y ∈ test, ⟪p.2,y⟫ = ⟪p.1,adj y⟫

namespace FirstOrder

variable (D : FirstOrder H G)

/-- The test at which the adjoint is evaluated may depend on the
regularization and on the initial test, but not on the input. -/
structure Smoothing where
  J : ℕ → H → H × G
  values : ∀ i a, J i a ∈ D.graph
  approximation : ∀ a, Tendsto (fun i => (J i a).1) atTop (𝓝 a)
  C : ℝ
  commutator : ∀ i, ∀ y ∈ D.test, ∃ z ∈ D.test, ∀ a,
    |⟪(J i a).2,y⟫ - ⟪a,D.adj z⟫| ≤ C * ‖a‖ * ‖y‖

variable (R : D.Smoothing) {a : H}

/-- A weak solution has a uniformly bounded differentiated
regularization, tested against arbitrary vectors. -/
theorem residual_bound (ha : ∀ y ∈ D.test, ⟪a,D.adj y⟫ = 0) (i : ℕ) (y : G) :
    |⟪(R.J i a).2,y⟫| ≤ R.C * ‖a‖ * ‖y‖ := by
  refine D.dense.induction (P := fun v =>
    |⟪(R.J i a).2,v⟫| ≤ R.C * ‖a‖ * ‖v‖) ?_ (isClosed_le (by fun_prop) (by fun_prop)) y
  intro v hv
  obtain ⟨z,hz,h⟩ := R.commutator i v hv
  simpa only [ha z hz,sub_zero] using h a

include R in
theorem annihilator (ha : ∀ y ∈ D.test, ⟪a,D.adj y⟫ = 0) (x : H) (y : G)
    (h : ∀ p ∈ D.graph, ⟪p.1,x⟫ + ⟪p.2,y⟫ = 0) : ⟪a,x⟫ = 0 := by
  have hb : ∀ z ∈ D.test, |⟪a,x⟫| ≤ R.C * ‖a‖ * ‖z-y‖ := by
    intro z hz
    have ht : Tendsto (fun i => |⟪(R.J i a).1,x⟫ + ⟪(R.J i a).1,D.adj z⟫|)
        atTop (𝓝 |⟪a,x⟫|) := by
      have hv := R.approximation a
      simpa only [ha z hz,add_zero] using
        ((hv.inner (𝕜 := ℝ) tendsto_const_nhds (y := x)).add (hv.inner (𝕜 := ℝ) tendsto_const_nhds
          (y := D.adj z))).abs
    refine le_of_tendsto ht (Eventually.of_forall fun i => ?_)
    have hp := R.values i a
    rw [← D.by_parts _ hp _ hz,eq_neg_of_add_eq_zero_left (h _ hp),neg_add_eq_sub,
      ← inner_sub_right]
    exact D.residual_bound R ha i _
  have hy := D.dense.induction (P := fun z => |⟪a,x⟫| ≤ R.C * ‖a‖ * ‖z-y‖)
    hb (isClosed_le continuous_const (by fun_prop)) y
  simpa using hy

variable [CompleteSpace H] [CompleteSpace G]

include R in
theorem approximation (ha : ∀ y ∈ D.test, ⟪a,D.adj y⟫ = 0) :
    ∃ p : ℕ → H × G, (∀ i, p i ∈ D.graph) ∧
      Tendsto (fun i => (p i).1) atTop (𝓝 a) ∧
      Tendsto (fun i => (p i).2) atTop (𝓝 0) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ H G
  let T := D.graph.map e.symm.toLinearEquiv.toLinearMap
  have hc : e.symm (a,0) ∈ T.topologicalClosure := by
    rw [← T.orthogonal_orthogonal_eq_closure,Submodule.mem_orthogonal]
    intro v hv
    rw [real_inner_comm]
    change ⟪a,(e v).1⟫ + ⟪(0 : G),(e v).2⟫ = 0
    rw [inner_zero_left,add_zero]
    exact D.annihilator R ha _ _ fun p hp =>
      (Submodule.mem_orthogonal T v).mp hv (e.symm p) ⟨p,hp,rfl⟩
  obtain ⟨w,hw,ht⟩ := mem_closure_iff_seq_limit.mp hc
  have h' : Tendsto (fun i => e (w i)) atTop (𝓝 (a,(0 : G))) := by
    simpa using! (e.continuous.tendsto _).comp ht
  refine ⟨_,?_,h'.fst_nhds,h'.snd_nhds⟩
  intro i
  obtain ⟨p,hp,hpw⟩ := hw i
  change e.symm p = w i at hpw
  rwa [← hpw,e.apply_symm_apply]

end FirstOrder

variable (S : Submodule ℝ H) (u : H) (L : ℝ → H ≃L[ℝ] H)

namespace FirstOrder

variable (D : FirstOrder H G)

/-- On the initial closed form and on every exact perturbation,
integration against the adjoint reduces to testing against an exact
form. The latter is the differential of the lower-degree test. -/
def ClosedClass (t : ℝ) : Prop :=
  ∀ y ∈ D.test, ∃ d ∈ S, ∀ x ∈ insert u (S : Set H),
    ⟪x,D.adj y⟫ = ⟪L t x,L t d⟫

theorem weak_equation {t : ℝ} (hc : D.ClosedClass S u L t) (a : S.topologicalClosure)
    (ho : ∀ d ∈ S, ⟪L t (u + a.val),L t d⟫ = 0) :
    ∀ y ∈ D.test, ⟪u + a.val,D.adj y⟫ = 0 := by
  intro y hy
  obtain ⟨d,hd,h⟩ := hc y hy
  have he : closure (S : Set H) ⊆ {x : H | ⟪x,D.adj y⟫ = ⟪L t x,L t d⟫} :=
    closure_minimal (fun x hx => h x (mem_insert_of_mem _ hx))
      (isClosed_eq (by fun_prop) (by fun_prop))
  rw [inner_add_left,h _ (mem_insert _ _),show ⟪a.val,D.adj y⟫ = ⟪L t a.val,L t d⟫ from
    he a.prop,← inner_add_left,← map_add]
  exact ho d hd

end FirstOrder

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n+1)) ∞ M]
  [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  (o : TauCeti.Manifold.Orientation (𝓡∂ (n+1)) M (Fin (n+1))) (k : ℕ)

/-- A smooth realization of the differential and codifferential.
The two norm identities are checked on smooth forms alone. -/
structure SmoothSystem (t : ℝ) (G : Type*) [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] extends FirstOrder H G where
  closed : toFirstOrder.ClosedClass S u L t
  smoothing : toFirstOrder.Smoothing
  metric : RiemannianBundle (fun x : M => TangentSpace (𝓡∂ (n+1)) x)
  continuous_metric : letI := metric
    IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n+1)))
      (fun x : M => TangentSpace (𝓡∂ (n+1)) x)
  weight : M → ℝ
  realization : letI := metric
    letI := continuous_metric
    ∀ p ∈ graph, ∃ α : RoughForm (𝓡∂ (n+1)) M ℝ (k+1),
      ∃ F : FluxForm o weight α, F.errorIntegral = ‖p.2‖ ^ 2 ∧
        F.slopeIntegral =
          2 * ⟪L t p.1,deriv (fun s => (L s).toContinuousLinearMap) t p.1⟫

variable [CompleteSpace H] [CompleteSpace G]

omit [NeZero n] [T2Space M] in
theorem SmoothSystem.limit {t : ℝ} (D : SmoothSystem S u L o k t G)
    (a : S.topologicalClosure) (ho : ∀ d ∈ S, ⟪L t (u + a.val),L t d⟫ = 0) :
    Nonempty (FluxLimit o k (2 * ⟪L t (u+a.val),
      deriv (fun s => (L s).toContinuousLinearMap) t (u+a.val)⟫)) := by
  let _ := D.metric
  let _ := D.continuous_metric
  have ha := D.toFirstOrder.weak_equation S u L D.closed a ho
  obtain ⟨p,hp,hv,hw⟩ := D.toFirstOrder.approximation D.smoothing ha
  choose α F hF hF' using fun i => D.realization (p i) (hp i)
  refine ⟨⟨D.metric,D.continuous_metric,D.weight,α,F,?_,?_⟩⟩
  · simp_rw [hF']
    exact (tendsto_const_nhds (x := (2 : ℝ))).mul
      ((((L t).continuous.tendsto _).comp hv).inner
        (((deriv (fun s => (L s).toContinuousLinearMap) t).continuous.tendsto _).comp hv))
  · simp_rw [hF]
    simpa using hw.norm.pow 2

/-- Monotonicity from a smooth realization and a bounded commutator.
There is no regularity requirement on the weak minimizer. -/
theorem antitone_of_smooth_system
    (hL : ∀ t ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ 1 (fun s => (L s).toContinuousLinearMap) t)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, Nonempty (SmoothSystem S u L o k t G)) :
    AntitoneOn (leastEnergy (metricEnergy S u L)) (Icc 0 1) := by
  refine antitone_of_projected_flux S u L o k hL fun t ht a ho => ?_
  obtain ⟨D⟩ := h t ht
  exact D.limit S u L o k a ho

end

end Dar.Forms
