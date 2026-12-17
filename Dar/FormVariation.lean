module

public import Dar.FormCurvature
public import Mathlib.Analysis.Calculus.Deriv.Add
public import TauCeti.Analysis.Calculus.Deriv.Matrix
public import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
public import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Uncurry
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap

@[expose] public section

/-!
# Differentiation of the weighted Gram pairing

In a frame orthonormal at the point of calculation, let L be the
matrix of the varying metric. Its determinant times the pairing on
k-forms is differentiated at the identity. Alternating the derivative
of the pullback exhibits the result directly as a pairing of exterior
products. This also proves the cancellation for a Codazzi metric.
-/

open TauCeti Module ContinuousAlternatingMap
open scoped RealInnerProductSpace

namespace Dar.Forms

noncomputable section

variable {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Fintype ι] {k : ℕ} (b : OrthonormalBasis ι ℝ V)

theorem exterior_uncurry (u : V) (α : Form V k) :
    exterior u α = alternatizeUncurryFinCLM ℝ V ℝ ((innerSL ℝ u).smulRight α) := by
  ext w
  rw [exterior_apply,alternatizeUncurryFinCLM_apply,
    alternatizeUncurryFin_smulRight_apply_eq_wedge]

/-- Alternating a family of forms in an orthonormal frame. -/
theorem alternation (D : V →L[ℝ] Form V k) :
    alternatizeUncurryFinCLM ℝ V ℝ D = ∑ i, exterior (b i) (D (b i)) := by
  have he : D = ∑ i, (innerSL ℝ (b i)).smulRight (D (b i)) := by
    apply ContinuousLinearMap.ext
    intro x
    simpa only [_root_.sum_apply,ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply,_root_.map_sum,map_smul] using congrArg D (b.sum_repr' x).symm
  simp only [exterior_uncurry,← _root_.map_sum]
  exact congrArg _ he

theorem pullback_derivative (L : V →L[ℝ] V) (α : Form V (k+1)) :
    α.fderivCompContinuousLinearMap (.id ℝ V) L =
      ∑ i, exterior (b i) (α.curryLeft (L (b i))) := by
  rw [fderivCompContinuousLinearMap_eq_alternatizeUncurryFin,ContinuousLinearMap.comp_apply,
    alternation b]
  rfl

variable [DecidableEq ι]

/-- Matrix of the metric relative to the orthonormal frame. -/
def components (L : V →L[ℝ] V) : Matrix ι ι ℝ := fun i j => ⟪b i,L (b j)⟫

omit [FiniteDimensional ℝ V] in
theorem components_id : components b (.id ℝ V) = 1 := by
  ext i j
  exact (orthonormal_iff_ite.mp b.orthonormal i j).trans Matrix.one_apply.symm

/-- The determinant-weighted Gram pairing in a fixed frame. -/
def weightedPair (L : V →L[ℝ] V) (α β : Form V k) : ℝ :=
  (components b L).det * alternatingFormInner V k (α.compContinuousLinearMap L.inverse) β

theorem weightedPair_id (α β : Form V k) :
    weightedPair b (.id ℝ V) α β = alternatingFormInner V k α β := by
  rw [weightedPair,components_id,Matrix.det_one,one_mul,ContinuousLinearMap.inverse_id]
  rfl

variable {M : ℝ → V →L[ℝ] V} {C : V →L[ℝ] V} {t : ℝ}

omit [FiniteDimensional ℝ V] in
theorem det_derivative (hM : HasDerivAt M C t) (ht : M t = .id ℝ V) :
    HasDerivAt (fun s => (components b (M s)).det) (∑ i, ⟪b i,C (b i)⟫) t := by
  have h : ∀ i j, HasDerivAt (fun s => components b (M s) i j) (components b C i j) t := by
    intro i j
    have h' : HasDerivAt (fun s => M s (b j)) (C (b j)) t := by
      simpa using hM.clm_apply (hasDerivAt_const t (b j))
    exact (innerSL ℝ (b i)).hasFDerivAt.comp_hasDerivAt t h'
  have hd := Matrix.hasDerivAt_det_of_entries_adjugate
    (A := fun s => components b (M s)) (A' := components b C) h
  rw [ht,components_id,Matrix.adjugate_one,one_mul] at hd
  exact hd

omit [DecidableEq ι] in
theorem inverse_pullback_derivative (hM : HasDerivAt M C t) (ht : M t = .id ℝ V)
    (α : Form V (k+1)) :
    HasDerivAt (fun s => α.compContinuousLinearMap (M s).inverse)
      (-(∑ i, exterior (b i) (α.curryLeft (C (b i))))) t := by
  have hi : HasDerivAt (fun s => (M s).inverse) (-C) t := by
    have he : (M t).IsInvertible := by rw [ht]; exact ⟨.refl ℝ V,rfl⟩
    simpa only [ht,ContinuousLinearMap.inverse_id,ContinuousLinearMap.id_comp,
      ContinuousLinearMap.comp_id] using hM.clm_inverse_of_completeSpace he
  have hd := ((hasFDerivAt_const (𝕜 := ℝ) α t).continuousAlternatingMapCompContinuousLinearMap
    hi.hasFDerivAt).hasDerivAt
  simpa only [ht,ContinuousLinearMap.inverse_id,ContinuousLinearMap.comp_zero,zero_add,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.toSpanSingleton_apply,one_smul,map_neg,
    _root_.neg_apply,Finset.sum_neg_distrib,pullback_derivative b] using hd

/-- The first variation, polarized in the two forms. -/
def mixedVariation (C : V →L[ℝ] V) (α β : Form V k) : ℝ :=
  ∑ i, alternatingFormInner V (k+1) (exterior (b i) α) (exterior (C (b i)) β)

omit [DecidableEq ι] in
theorem mixedVariation_eq (C : V →L[ℝ] V) (α β : Form V (k+1)) :
    mixedVariation b C α β =
      (∑ i, ⟪b i,C (b i)⟫) * alternatingFormInner V (k+1) α β -
        alternatingFormInner V (k+1) (∑ i, exterior (b i) (α.curryLeft (C (b i)))) β := by
  simp only [mixedVariation,exterior_inner,Finset.sum_sub_distrib,Finset.sum_mul,
    _root_.map_sum,LinearMap.sum_apply]
  simp only [exterior_adjoint]

/-- Derivative of the determinant times the Gram pairing on positive
degree forms in a frame orthonormal at t. -/
theorem weightedPair_derivative (hM : HasDerivAt M C t) (ht : M t = .id ℝ V)
    (α β : Form V (k+1)) :
    HasDerivAt (fun s => weightedPair b (M s) α β) (mixedVariation b C α β) t := by
  let p := ((alternatingFormInner V (k+1)).flip β).toContinuousLinearMap
  have hp := p.hasFDerivAt.comp_hasDerivAt t (inverse_pullback_derivative b hM ht α)
  have hd := (det_derivative b hM ht).mul hp
  simp only [Function.comp_apply,ht,components_id,Matrix.det_one,one_mul,
    ContinuousLinearMap.inverse_id,map_neg] at hd
  rw [mixedVariation_eq,sub_eq_add_neg]
  exact hd

theorem variation_derivative (hM : HasDerivAt M C t) (ht : M t = .id ℝ V)
    (α : Form V (k+1)) :
    HasDerivAt (fun s => weightedPair b (M s) α α) (variation b (fun i => C (b i)) α) t :=
  weightedPair_derivative b hM ht α α

omit [DecidableEq ι] in
/-- Differentiated complementary minors have zero divergence in each
alternating block when the derivative of the metric is Codazzi. -/
theorem codazzi_variation (L : ι → V →L[ℝ] V)
    (hL : ∀ i j, L i (b j) = L j (b i)) (α : Form V k) (β : Form V (k+1)) :
    ∑ i, mixedVariation b (L i) (exterior (b i) α) β = 0 := by
  unfold mixedVariation
  apply eq_zero_of_neg_eq
  conv_lhs => rw [Finset.sum_comm]
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hL,exterior_anticomm (b i),map_neg,LinearMap.neg_apply,neg_neg]

theorem codazzi_cancellation (M : ι → ℝ → V →L[ℝ] V) (L : ι → V →L[ℝ] V)
    (hM : ∀ i, HasDerivAt (M i) (L i) t) (ht : ∀ i, M i t = .id ℝ V)
    (hL : ∀ i j, L i (b j) = L j (b i)) (α : Form V k) (β : Form V (k+1)) :
    HasDerivAt (fun s => ∑ i, weightedPair b (M i s) (exterior (b i) α) β) 0 t := by
  rw [← codazzi_variation b L hL α β]
  exact HasDerivAt.fun_sum fun i _ => weightedPair_derivative b (hM i) (ht i) _ _

end

end Dar.Forms
