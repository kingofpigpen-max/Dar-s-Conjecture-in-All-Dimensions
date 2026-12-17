module

public import Dar.SectionCutoff
public import Mathlib.Algebra.QuadraticDiscriminant

/-!
# The second derivative of a localized potential

The principal term in the product rule is positive semidefinite at almost every
point. Its horizontal entries have the scale of the original Hessian.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped RealInnerProductSpace Pointwise NNReal ENNReal ContDiff

namespace Dar.Sections

open MixedDerivative

variable {X ι : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] {D : Set X} {f : X → ℝ} {G : X → X} {E : Submodule ℝ X}
  {l : Filter ι} {h : ι → ℝ} {L : ι → X ≃L[ℝ] X} {α C : ℝ}


namespace Cutoff

theorem quadratic {x : X} (hf : ConvexOn ℝ D f)
    (hg : ∀ᶠ y in 𝓝 x, y ∈ D ∧ HasGradientAt f (G y) y)
    (hd : DifferentiableAt ℝ G x) :
    (∀ v w, ⟪fderiv ℝ G x v,w⟫ = ⟪fderiv ℝ G x w,v⟫) ∧
    ∀ v, 0 ≤ ⟪fderiv ℝ G x v,v⟫ := by
  constructor
  · let T := (InnerProductSpace.toDual ℝ X).toContinuousLinearMap
    exact second_derivative_symmetric_of_eventually (f' := T ∘ G)
      (hg.mono fun _ hy => hy.2.hasFDerivAt) (T.hasFDerivAt.comp x hd.hasFDerivAt)
  intro v
  let p (t : ℝ) := x+t • v
  have hp : HasDerivAt p v 0 := by
    simpa only [p,one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)
  have hp' : p 0 = x := by simp [p]
  have hd' : HasDerivAt (G ∘ p) (fderiv ℝ G x v) 0 :=
    (show HasFDerivAt G (fderiv ℝ G x) (p 0) by rw [hp']; exact hd.hasFDerivAt).comp_hasDerivAt _ hp
  apply ge_of_tendsto (hd'.tendsto_slope_zero_right.inner (tendsto_const_nhds (x := v)))
  have hc : Tendsto p (𝓝[>] (0:ℝ)) (𝓝 x) :=
    by simpa only [hp'] using hp.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  filter_upwards [hc.eventually hg,self_mem_nhdsWithin] with t ht ht'
  have ht'' : 0 < t := ht'
  obtain ⟨hx,hx'⟩ := hg.self_of_nhds
  have h₁ := support hf hx ht.1 hx'
  have h₂ := support hf ht.1 hx ht.2
  have he : p t - x = t • v := add_sub_cancel_left _ _
  rw [he,real_inner_smul_right] at h₁
  rw [← neg_sub,he,inner_neg_right,real_inner_smul_right] at h₂
  rw [zero_add,Function.comp_apply,Function.comp_apply,hp',real_inner_smul_left,inner_sub_left]
  apply mul_nonneg (inv_pos.mpr ht'').le
  apply nonneg_of_mul_nonneg_right _ ht''
  linarith only [h₁,h₂]

variable (χ : ContDiffBump (0:X))

noncomputable def main (G : X → X) (h : ι → ℝ) (L : ι → X ≃L[ℝ] X)
    (i : ι) (v w x : X) :=
  χ x * ((h i)⁻¹ * ⟪fderiv ℝ G (L i x) (L i v), L i w⟫)

noncomputable def remainder (u : X → ℝ) (v w x : X) :=
  (fderiv ℝ (χ : X → ℝ) x v) * MixedDerivative.slope u w x +
  (fderiv ℝ (χ : X → ℝ) x w) * MixedDerivative.slope u v x +
  (fderiv ℝ (fderiv ℝ (χ : X → ℝ)) x v w) * u x

theorem product {i : ι} {x : X}
    (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (potential f h L i) y ∧
      ∀ v, fderiv ℝ (potential f h L i) y v = (h i)⁻¹ * ⟪G (L i y),L i v⟫)
    (hd : DifferentiableAt ℝ G (L i x)) (v w : X) :
    partial₂ ((χ : X → ℝ) * potential f h L i) v w x =
      main χ G h L i v w x + remainder χ (potential f h L i) v w x := by
  let U := potential f h L i
  let T := InnerProductSpace.toDual ℝ X (L i w)
  let W (z : X) := (h i)⁻¹ * T (G (L i z))
  let P (z : X) := fderiv ℝ (χ : X → ℝ) z w
  have hχ : Differentiable ℝ (χ : X → ℝ) := χ.contDiff.differentiable (n := 1) (by simp)
  have hχ' : Differentiable ℝ (fderiv ℝ (χ : X → ℝ)) :=
    ((χ.contDiff (n := 2)).fderiv_right (m := 1) (by norm_num)).differentiable (by simp)
  have he : MixedDerivative.slope ((χ : X → ℝ) * U) w =ᶠ[𝓝 x]
      ((χ : X → ℝ) * W + U * P) := by
    filter_upwards [hf] with y hy
    simp only [MixedDerivative.slope,U,Pi.add_apply,Pi.mul_apply,
      fderiv_mul (hχ y) hy.1,add_apply,smul_apply,
      smul_eq_mul,hy.2]
    rw [real_inner_comm]
    rfl
  have hW := (T.hasFDerivAt.comp x
    (hd.hasFDerivAt.comp x (L i).hasFDerivAt)).const_smul (h i)⁻¹
  have hP := ((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp x (hχ' x).hasFDerivAt)
  have ht := ((hχ x).hasFDerivAt.mul hW).add (hf.self_of_nhds.1.hasFDerivAt.mul hP)
  rw [partial₂,he.lineDeriv_eq]
  refine (ht.hasLineDerivAt v).lineDeriv.trans ?_
  simp only [main,remainder,MixedDerivative.slope,add_apply,
    smul_apply,ContinuousLinearMap.comp_apply,smul_eq_mul,
    ContinuousLinearMap.apply_apply,Pi.smul_apply,ContinuousLinearEquiv.coe_coe,Function.comp_apply,
    hf.self_of_nhds.2,T,InnerProductSpace.toDual_apply_apply]
  rw [real_inner_comm (L i w) (fderiv ℝ G (L i x) (L i v)),real_inner_comm (L i w) (G (L i x))]
  ring

theorem horizontal {i : ι} {x v w : X} (hh : 0 < h i)
    (hv : L i v = √(h i) • v) (hw : L i w = √(h i) • w) :
    main χ G h L i v w x = χ x * ⟪fderiv ℝ G (L i x) v,w⟫ := by
  rw [main,hv,hw,map_smul,real_inner_smul_left,real_inner_smul_right,
    ← mul_assoc (√(h i)),← pow_two,Real.sq_sqrt hh.le,inv_mul_cancel_left₀ hh.ne']

theorem cauchy {i : ι} {x : X} (hh : 0 < h i)
    (hs : ∀ v w, ⟪fderiv ℝ G (L i x) v,w⟫ = ⟪fderiv ℝ G (L i x) w,v⟫)
    (hp : ∀ v, 0 ≤ ⟪fderiv ℝ G (L i x) v,v⟫) (v w : X) :
    main χ G h L i v w x ^ 2 ≤ main χ G h L i v v x * main χ G h L i w w x := by
  have he : ∀ t : ℝ, 0 ≤ main χ G h L i v v x * (t*t) +
      2*main χ G h L i v w x * t + main χ G h L i w w x := by
    intro t
    have hn : 0 ≤ main χ G h L i (t • v + w) (t • v + w) x :=
      mul_nonneg χ.nonneg (mul_nonneg (inv_pos.mpr hh).le (hp _))
    simp only [main,map_add,map_smul,inner_add_left,inner_add_right,
      real_inner_smul_left,real_inner_smul_right,hs (L i w) (L i v)] at hn ⊢
    linarith only [hn]
  have hd := discrim_le_zero he
  unfold discrim at hd
  linarith only [hd]

end Cutoff
end Dar.Sections
