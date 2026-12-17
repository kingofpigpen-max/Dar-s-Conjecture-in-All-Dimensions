module

public import Dar.FormOperator

@[expose] public section

/-!
# Checking the commutator on the original test fields

The inverse image of a test in the completion is not unique.
The approximate identity in the graph implies that the value of
the formal adjoint is nevertheless independent of this choice.
We can thus check the commutator before completion, using only the
two integral inner products on the original fields.
-/

open Filter Set
open scoped RealInnerProductSpace Topology

namespace Dar.Forms.EnergySpace

noncomputable section

variable {A B : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
  {Q : A → ℝ} {P : B → ℝ} (X : EnergySpace A Q) (R : EnergySpace B P)
  (D : Submodule ℝ (A × B)) (T : B → X.Space)
  (h : ∀ a z, (a,z) ∈ D → ∀ y, ⟪R.embed z,R.embed y⟫ = ⟪X.embed a,T y⟫)

structure CoreKernel where
  regularize : ℕ → X.Space → A
  smooth : ∀ i a, ∃ b, (regularize i a,b) ∈ D
  continuous : ∀ i, Continuous (fun a => X.embed (regularize i a))
  convergence : ∀ a, Tendsto (fun i => X.embed (regularize i a)) atTop (𝓝 a)
  C : ℝ
  bound : ∀ i y, ∃ z : B, ∀ a : A,
    |⟪X.embed (regularize i (X.embed a)),T y⟫ - ⟪X.embed a,T z⟫| ≤
      C * ‖X.embed a‖ * ‖R.embed y‖

namespace CoreKernel

variable (J : X.CoreKernel R D T)

include h J in
theorem adjoint_unique {z y : B} (he : R.embed y = R.embed z) : T y = T z := by
  apply ext_inner_left ℝ
  intro a
  have hl := J.convergence a
  apply tendsto_nhds_unique (hl.inner (𝕜 := ℝ) tendsto_const_nhds (y := T y))
  apply (hl.inner (𝕜 := ℝ) tendsto_const_nhds (y := T z)).congr'
  refine Eventually.of_forall fun i => ?_
  obtain ⟨b,hb⟩ := J.smooth i a
  exact (h _ _ hb z).symm.trans ((congrArg (fun v => ⟪R.embed b,v⟫) he.symm).trans
    (h _ _ hb y))

include J in
theorem estimate (i : ℕ) (y : B) :
    ∃ z : B, ∀ a : X.Space, |⟪X.embed (J.regularize i a),T y⟫ - ⟪a,T z⟫| ≤
      J.C * ‖a‖ * ‖R.embed y‖ := by
  obtain ⟨z,hz⟩ := J.bound i y
  have hc := J.continuous i
  refine ⟨z,fun a => X.dense.induction_on a ?_ hz⟩
  exact isClosed_le (by fun_prop) (by fun_prop)

def smoothing : (X.system R D T h).Smoothing where
  J i a := (X.embed (J.regularize i a),R.embed (J.smooth i a).choose)
  values i a := ⟨(J.regularize i a,(J.smooth i a).choose),(J.smooth i a).choose_spec,rfl⟩
  approximation := J.convergence
  C := J.C
  commutator := by
    rintro i _ ⟨y,rfl⟩
    obtain ⟨z,hz⟩ := J.estimate X R D T i y
    refine ⟨R.embed z,⟨z,rfl⟩,fun a => ?_⟩
    change |⟪R.embed (J.smooth i a).choose,R.embed y⟫ -
      ⟪a,T (R.represent (R.embed z))⟫| ≤ J.C * ‖a‖ * ‖R.embed y‖
    rw [h _ _ (J.smooth i a).choose_spec,
      J.adjoint_unique X R D T h (R.represent_eq (y := R.embed z) ⟨z,rfl⟩)]
    exact hz a

end CoreKernel

end

end Dar.Forms.EnergySpace
