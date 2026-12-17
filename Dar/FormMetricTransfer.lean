module

public import Dar.FormMetricComparison

@[expose] public section

/-!
# Reading every action on a single completion

A comparison on the smooth space makes the second norm Lipschitz
in the first. In particular it vanishes on the kernel of the
first. Extending the norm and squaring gives a continuous energy
on the common completion. This suffices to pass the lower bound
of the class to every point of its closure.
-/

open TauCeti Module Metric Bundle Filter Set MeasureTheory
open scoped Manifold ContDiff RealInnerProductSpace Topology NNReal

namespace Dar.Forms

noncomputable section

namespace EnergySpace

variable {A : Type*} [AddCommGroup A] [Module ℝ A] {Q R : A → ℝ}
  (D : EnergySpace A Q) (F : EnergySpace A R)

include F in
theorem transfer {c : ℝ} (hc : 0 < c) (h : ∀ a, R a ≤ c * Q a) :
    ∃ g : D.Space → ℝ, Continuous g ∧ ∀ a, g (D.embed a) = R a := by
  classical
  let C : ℝ≥0 := ⟨Real.sqrt c,Real.sqrt_nonneg c⟩
  have hd (a b : A) : dist ‖F.embed a‖ ‖F.embed b‖ ≤ (C : ℝ) * dist (D.embed a) (D.embed b) := by
    refine (dist_norm_norm_le _ _).trans ?_
    rw [dist_eq_norm,← map_sub,← map_sub]
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [F.action,mul_pow,D.action]
    change R _ ≤ (Real.sqrt c)^2 * Q _
    rw [Real.sq_sqrt hc.le]
    exact h _
  let f : D.Space → ℝ := fun x => if hx : x ∈ range D.embed then ‖F.embed hx.choose‖ else 0
  have hf (a : A) : f (D.embed a) = ‖F.embed a‖ := by
    have ha : D.embed a ∈ range D.embed := mem_range_self a
    dsimp only [f]
    rw [dite_eq_left ha]
    have he := hd ha.choose a
    rw [ha.choose_spec,dist_self,mul_zero] at he
    exact dist_le_zero.mp he
  have hl : LipschitzOnWith C f (range D.embed) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
    rw [hf,hf]
    exact hd a b
  obtain ⟨g,hg,he⟩ := hl.extend_real
  refine ⟨fun x => g x ^ 2,hg.continuous.pow _,fun a => ?_⟩
  dsimp only
  rw [← he (mem_range_self a),hf,F.action]

theorem closure_lower (S : Submodule ℝ A) (a : A) {g : D.Space → ℝ} (hg : Continuous g)
    (he : ∀ b, g (D.embed b) = R b) (b : (D.perturbations S).topologicalClosure)
    (hb : BddBelow (range (fun d : S => R (a+d.val)))) :
    sInf (range (fun d : S => R (a+d.val))) ≤ g (D.embed a + b.val) := by
  have h : closure (D.perturbations S : Set D.Space) ⊆
      {x | sInf (range (fun d : S => R (a+d.val))) ≤ g (D.embed a + x)} := by
    refine closure_minimal ?_ (isClosed_le continuous_const (hg.comp (continuous_const.add continuous_id)))
    rintro _ ⟨d,hd,rfl⟩
    change _ ≤ g (D.embed a + D.embed d)
    rw [← map_add,he]
    exact csInf_le hb (mem_range_self (⟨d,hd⟩ : S))
  exact h b.prop

end EnergySpace

namespace Projective.Pole

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] {n k : ℕ} [Fact (finrank ℝ W = n+1+1)]
  (o : Orientation ℝ W (Fin (n+1+1))) {H Z : W → ℝ} {p t s : ℝ}

theorem action_transfer (hH : Support H) (hZ : Support Z) (hp : p ∈ Icc (0 : ℝ) 1)
    (ht : 0 < t) (hs : s ∈ Icc (0 : ℝ) 1) :
    let D := integralSpace o k hH hZ hp ht
    ∃ g : D.Space → ℝ, Continuous g ∧ ∀ a, g (D.embed a) = actionIntegral o H Z t a.val s := by
  obtain ⟨c,hc,h⟩ := action_dominated (k := k) o hH hZ hp hs ht
  exact (integralSpace o k hH hZ hp ht).transfer (integralSpace o k hH hZ hs ht) hc h

end Projective.Pole

end

end Dar.Forms
