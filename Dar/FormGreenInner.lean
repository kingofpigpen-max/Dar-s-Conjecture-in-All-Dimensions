module

public import Dar.FormGreenLinear

@[expose] public section

/-!
# The two adjacent degrees in the integral inner product

The metric pairing integrated over the level gives the Hilbert
product of embedded forms. We express the integration by parts
identity in this product, allowing any smooth representatives of
the two derivatives on the open level.
-/

open Module Metric Filter TauCeti Set MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Dar.Forms

noncomputable section

theorem EnergySpace.inner_of_add {A : Type*} [AddCommGroup A] [Module ℝ A] {Q : A → ℝ}
    (D : EnergySpace A Q) {x y : A} {z : ℝ} (h : Q (x+y) = Q x + 2*z + Q y) :
    ⟪D.embed x,D.embed y⟫ = z := by
  rw [← D.action,← D.action,← D.action,map_add,norm_add_sq_real] at h
  linarith only [h]

namespace Projective.Pole

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {n k : ℕ} [Fact (finrank ℝ W = n+1+1)] (o : Orientation ℝ W (Fin (n+1+1)))
  {F B H Z : W → ℝ} {t p : ℝ} {u : sphere (0 : W) 1}

theorem centerPair_add (a d e : Form (Plane n) k) :
    centerPair o F B u (a+d) e = centerPair o F B u a e + centerPair o F B u d e := by
  have he (L : Plane n →L[ℝ] Plane n) :
      (a+d).compContinuousLinearMap L = a.compContinuousLinearMap L +
        d.compContinuousLinearMap L := by ext; rfl
  simp only [centerPair,chartPair,weightedPair,he,map_add,LinearMap.add_apply,mul_add,add_div]

def HasD (F : W → ℝ) (t : ℝ) (β : fields W n k) (α : fields W n (k+1)) : Prop :=
  ∀ u, t < onSphere F u → dMap o u β = valueMap o u α

def HasTrace (F B : W → ℝ) (t : ℝ) (α : fields W n (k+1)) (β : fields W n k) : Prop :=
  ∀ u, t < onSphere F u → traceMap o F B u α = valueMap o u β

variable [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]

def fieldIntegral (F B : W → ℝ) (t : ℝ) (a d : fields W n k) : ℝ :=
  ∫ u in {u | t < onSphere F u}, fieldPair o F B a.val d.val u ∂(roundMeasure W n)

variable (hF : Defining F) (hB : Support B) (ht : 0 < t)

include hF hB ht in
theorem fieldIntegral_add (a d e : fields W n k) :
    fieldIntegral o F B t (a+d) e = fieldIntegral o F B t a e + fieldIntegral o F B t d e := by
  unfold fieldIntegral
  rw [← integral_add (fieldPair_integrable o hF hB ht a.prop e.prop)
    (fieldPair_integrable o hF hB ht d.prop e.prop)]
  congr 1
  funext u
  change centerPair o F B u (valueMap o u (a+d)) _ = _
  rw [map_add,centerPair_add]
  rfl

theorem fieldIntegral_smul (r : ℝ) (a d : fields W n k) :
    fieldIntegral o F B t (r • a) d = r * fieldIntegral o F B t a d := by
  unfold fieldIntegral
  rw [← integral_const_mul]
  congr 1
  funext u
  change centerPair o F B u (valueMap o u (r • a)) _ = _
  rw [map_smul,centerPair_smul]
  rfl

include hF hB ht in
theorem fieldIntegral_symm (a d : fields W n k) :
    fieldIntegral o F B t a d = fieldIntegral o F B t d a := by
  have hf := (hF.onSphere_smooth (n := n)).continuous
  exact setIntegral_congr_fun (measurableSet_lt measurable_const hf.measurable) fun u hu =>
    centerPair_symm o hF hB (ht.trans hu) _ _

include hF hB ht in
theorem fieldIntegral_nn (a : fields W n k) : 0 ≤ fieldIntegral o F B t a a := by
  have hf := (hF.onSphere_smooth (n := n)).continuous
  exact setIntegral_nonneg (measurableSet_lt measurable_const hf.measurable)
    fun u hu => center_nonneg o hF hB (ht.trans hu) _

include hF hB ht in
theorem fieldIntegral_expand (a d : fields W n k) :
    fieldIntegral o F B t (a+d) (a+d) = fieldIntegral o F B t a a +
      2 * fieldIntegral o F B t a d + fieldIntegral o F B t d d := by
  rw [fieldIntegral_add o hF hB ht,fieldIntegral_symm o hF hB ht a,
    fieldIntegral_symm o hF hB ht d (a+d),fieldIntegral_add o hF hB ht,
    fieldIntegral_add o hF hB ht,fieldIntegral_symm o hF hB ht d a]
  ring

variable (hH : Support H) (hZ : Support Z) (hp : p ∈ Icc (0 : ℝ) 1)

include hH hZ ht in
theorem fieldIntegral_self (a : sections W n k) :
    fieldIntegral (k := k+1) o (Z-H) (H + p • (Z-H)) t a a = actionIntegral o H Z t a.val p := by
  have hf := ((hH.difference hZ).onSphere_smooth (n := n)).continuous
  apply setIntegral_congr_fun (measurableSet_lt measurable_const hf.measurable)
  intro u hu
  have he : ((Z-H) ∘ lift o u) 0 = onSphere (Z-H) u := by simp [lift,onSphere]
  rw [fieldPair,centerPair,chartPair_hessian _ (he.trans_ne (ht.trans hu).ne'),he]
  rfl

theorem fieldIntegral_inner (a d : sections W n k) :
    let D := integralSpace o k hH hZ hp ht
    ⟪D.embed a,D.embed d⟫ = fieldIntegral (k := k+1) o (Z-H) (H + p • (Z-H)) t a d := by
  apply EnergySpace.inner_of_add
  rw [← fieldIntegral_self o ht hH hZ,← fieldIntegral_self o ht hH hZ,
    ← fieldIntegral_self o ht hH hZ]
  exact fieldIntegral_expand o (hH.difference hZ) (hH.segment hZ hp) ht a d

variable [NeZero n]

include hH hZ hp ht in
theorem fieldIntegral_green (hg : ∀ u, onSphere (Z-H) u = t → GoodLevel o H Z p u)
    {a : fields W n (k+1)} {b : fields W n k} {c : fields W n k} {d : fields W n (k+1)}
    (ha : Absolute o H Z p t a.val)
    (hc : HasTrace o (Z-H) (H + p • (Z-H)) t a c) (hd : HasD o (Z-H) t b d) :
    fieldIntegral o (Z-H) (H + p • (Z-H)) t b c +
      fieldIntegral o (Z-H) (H + p • (Z-H)) t d a = 0 := by
  have hf := hH.difference hZ
  have hs := hH.segment hZ hp
  unfold fieldIntegral
  rw [← integral_add (fieldPair_integrable o hf hs ht b.prop c.prop)
      (fieldPair_integrable o hf hs ht d.prop a.prop),
    ← green_on_path o hH hZ hp ht hg b.prop a.prop ha]
  apply setIntegral_congr_fun (measurableSet_lt measurable_const
    (hf.onSphere_smooth (n := n)).continuous.measurable)
  intro u hu
  let F := Z-H
  let B := H + p • (Z-H)
  change centerPair o F B u (valueMap o u b) (valueMap o u c) +
    centerPair o F B u (valueMap o u d) (valueMap o u a) = _
  rw [← hc u hu,← hd u hu]
  rfl

end Projective.Pole

end

end Dar.Forms
