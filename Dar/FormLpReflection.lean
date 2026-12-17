module

public import Dar.FormLpZero

@[expose] public section

/-!
# Reflection of L² alternating forms

Reflecting both the argument and the tensor gives an involution.
We extend by zero from the positive side and add its reflection.
The resulting invariant field restricts to the original one.
-/

open Module Filter Set MeasureTheory
open scoped Topology RealInnerProductSpace

namespace Dar.Forms.Halfspace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (e : E) {k : ℕ}

abbrev FormLp (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (k : ℕ) :=
  Lp (Form E k) 2 (volume : Measure E)

def reflectL (k : ℕ) : FormLp E k →L[ℝ] FormLp E k :=
  ((pullCLM (reflectionMap e) k).compLpL 2 volume).comp
    (Lp.compMeasurePreservingₗᵢ ℝ _ (mirror e).measurePreserving).toContinuousLinearMap

theorem reflectL_eq (a : FormLp E k) {f : E → Form E k} (h : a =ᵐ[volume] f) :
    reflectL e k a =ᵐ[volume] pull (reflectionMap e) f := by
  let b := Lp.compMeasurePreserving _ (mirror e).measurePreserving a
  have hp := (pullCLM (reflectionMap e) k).coeFn_compLpL b
  refine hp.trans ?_
  filter_upwards [Lp.coeFn_compMeasurePreserving a (mirror e).measurePreserving,
    (mirror e).measurePreserving.quasiMeasurePreserving.ae h] with x hx he
  change pullCLM (reflectionMap e) k (Lp.compMeasurePreserving _ _ a x) = _
  rw [hx,Function.comp_apply,he]
  rfl

theorem reflectL_twice (a : FormLp E k) : reflectL e k (reflectL e k a) = a := by
  apply Lp.ext
  refine (reflectL_eq e _ (reflectL_eq e a EventuallyEq.rfl)).trans ?_
  refine Eventually.of_forall fun x => ?_
  ext v
  have he (x) : reflectionMap e (reflectionMap e x) = x := Submodule.reflection_reflection _ _
  have hv : reflectionMap e ∘ reflectionMap e ∘ v = v := funext fun i => he (v i)
  simp only [pull,he,ContinuousAlternatingMap.compContinuousLinearMap_apply,hv]

def averageL (k : ℕ) : FormLp E k →L[ℝ] FormLp E k :=
  (2 : ℝ)⁻¹ • (ContinuousLinearMap.id ℝ _ + reflectL e k)

theorem averageL_eq (a : FormLp E k) {f : E → Form E k} (h : a =ᵐ[volume] f) :
    averageL e k a =ᵐ[volume] averageForm e f := by
  change ⇑((2 : ℝ)⁻¹ • (a + reflectL e k a)) =ᵐ[volume] _
  refine (Lp.coeFn_smul _ _).trans ?_
  filter_upwards [Lp.coeFn_add a (reflectL e k a),h,reflectL_eq e _ h] with x hx ha hr
  rw [Pi.smul_apply,hx,Pi.add_apply,ha,hr]
  rfl

variable {s : Set E} (hs : MeasurableSet s)

def doubleL (hs : MeasurableSet s) (k : ℕ) :
    Lp (Form E k) 2 (volume.restrict s) →L[ℝ] FormLp E k :=
  (ContinuousLinearMap.id ℝ _ + reflectL e k).comp (zeroL hs).toContinuousLinearMap

theorem average_double (a : Lp (Form E k) 2 (volume.restrict s)) :
    averageL e k (doubleL e hs k a) = doubleL e hs k a := by
  let b : FormLp E k := zeroL hs a
  change (2 : ℝ)⁻¹ • ((b + reflectL e k b) + reflectL e k (b + reflectL e k b)) = _
  rw [map_add,reflectL_twice]
  change _ = b + reflectL e k b
  module

theorem doubleL_eq (a : Lp (Form E k) 2 (volume.restrict s)) :
    doubleL e hs k a =ᵐ[volume]
      (s.indicator a + pull (reflectionMap e) (s.indicator a)) := by
  let b : FormLp E k := zeroLp hs a
  refine (Lp.coeFn_add b (reflectL e k b)).trans ?_
  filter_upwards [zeroLp_eq hs a,reflectL_eq e b (zeroLp_eq hs a)] with x hx hy
  change b x + reflectL e k b x = _
  rw [hy,show b x = _ from hx]
  rfl

theorem double_restrict (hp : ∀ x ∈ s, 0 < ⟪e,x⟫)
    (a : Lp (Form E k) 2 (volume.restrict s)) :
    restrictL s (doubleL e hs k a) = a := by
  apply Lp.ext
  refine (restrictLp_eq s _).trans ?_
  filter_upwards [ae_restrict_mem hs,ae_restrict_of_ae (doubleL_eq e hs a)] with x hx he
  have hn : reflectionMap e x ∉ s := by
    intro hm
    have h : 0 < ⟪e,mirror e x⟫ := hp _ hm
    rw [mirror_height] at h
    exact (not_lt_of_ge (neg_nonpos.mpr (hp x hx).le)) h
  rw [he,Pi.add_apply,indicator_of_mem hx,pull,indicator_of_notMem hn]
  exact add_zero _

end

end Dar.Forms.Halfspace
