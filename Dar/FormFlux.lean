module

public import Dar.FormDivergence
public import Dar.FormVariation
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

/-!
# Directional divergence of the weighted flux

The curves in this calculation are components in a parallel frame
along the coordinate directions at one point. The frame is orthonormal
at the point of evaluation. Each directional derivative is taken at
the same parameter value.
-/

open TauCeti
open scoped RealInnerProductSpace

namespace Dar.Forms

noncomputable section

variable {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Fintype ι] {k : ℕ} (b : OrthonormalBasis ι ℝ V)
  {t : ℝ}

theorem gram_derivative {a d : ℝ → Form V k} {α β : Form V k}
    (ha : HasDerivAt a α t) (hd : HasDerivAt d β t) :
    HasDerivAt (fun s => alternatingFormInner V k (a s) (d s))
      (alternatingFormInner V k (a t) β + alternatingFormInner V k α (d t)) t := by
  let f := (alternatingFormEquiv V k).symm.toLinearMap.toContinuousLinearMap
  simp only [alternatingFormInner_apply]
  exact HasDerivAt.inner ℝ (f.hasFDerivAt.comp_hasDerivAt t ha)
    (f.hasFDerivAt.comp_hasDerivAt t hd)

theorem exterior_derivative (u : V) {a : ℝ → Form V k} {α : Form V k}
    (ha : HasDerivAt a α t) :
    HasDerivAt (fun s => exterior u (a s)) (exterior u α) t :=
  (exterior u).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t ha

variable [DecidableEq ι]

theorem weightedPair_product_rule {M : ℝ → V →L[ℝ] V} {C : V →L[ℝ] V}
    (hM : HasDerivAt M C t) (ht : M t = .id ℝ V)
    {a d : ℝ → Form V (k+1)} {α β : Form V (k+1)}
    (ha : HasDerivAt a α t) (hd : HasDerivAt d β t) :
    HasDerivAt (fun s => weightedPair b (M s) (a s) (d s))
      (mixedVariation b C (a t) (d t) + (alternatingFormInner V (k+1) (a t) β +
        alternatingFormInner V (k+1) α (d t))) t := by
  have hi : HasDerivAt (fun s => (M s).inverse) (-C) t := by
    have he : (M t).IsInvertible := by rw [ht]; exact ⟨.refl ℝ V,rfl⟩
    simpa only [ht,ContinuousLinearMap.inverse_id,ContinuousLinearMap.id_comp,
      ContinuousLinearMap.comp_id] using hM.clm_inverse_of_completeSpace he
  have hp : HasDerivAt (fun s => (a s).compContinuousLinearMap (M s).inverse)
      (α - ∑ i, exterior (b i) ((a t).curryLeft (C (b i)))) t := by
    have h := (ha.hasFDerivAt.continuousAlternatingMapCompContinuousLinearMap
      hi.hasFDerivAt).hasDerivAt
    have hid : ContinuousAlternatingMap.compContinuousLinearMapCLM (.id ℝ V) α = α := by
      ext; rfl
    simpa only [ht,ContinuousLinearMap.inverse_id,add_apply,hid,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.toSpanSingleton_apply,one_smul,
      map_neg,_root_.neg_apply,Finset.sum_neg_distrib,pullback_derivative b,sub_eq_add_neg] using h
  have he : (a t).compContinuousLinearMap (M t).inverse = a t := by
    rw [ht,ContinuousLinearMap.inverse_id]
    rfl
  refine ((det_derivative b hM ht).mul (gram_derivative hp hd)).congr_deriv ?_
  rw [he]
  simp only [ht,components_id,Matrix.det_one,one_mul,mixedVariation_eq,
    map_sub,LinearMap.sub_apply]
  ring

/-- The differentiated contraction. Only the derivatives of a and d
remain after summation over the frame. -/
theorem contracted_product_rule (M : ι → ℝ → V →L[ℝ] V) (L : ι → V →L[ℝ] V)
    (hM : ∀ i, HasDerivAt (M i) (L i) t) (ht : ∀ i, M i t = .id ℝ V)
    (hL : ∀ i j, L i (b j) = L j (b i))
    {a : ι → ℝ → Form V k} {d : ι → ℝ → Form V (k+1)}
    {A : Form V k} {B : Form V (k+1)} {da : ι → Form V k} {dd : ι → Form V (k+1)}
    (ha : ∀ i, HasDerivAt (a i) (da i) t) (hd : ∀ i, HasDerivAt (d i) (dd i) t)
    (ha₀ : ∀ i, a i t = A) (hd₀ : ∀ i, d i t = B) :
    HasDerivAt (fun s => ∑ i, weightedPair b (M i s) (exterior (b i) (a i s)) (d i s))
      (∑ i, (alternatingFormInner V (k+1) (exterior (b i) A) (dd i) +
        alternatingFormInner V (k+1) (exterior (b i) (da i)) B)) t := by
  have hi (i : ι) := weightedPair_product_rule b (hM i) (ht i)
    (exterior_derivative (b i) (ha i)) (hd i)
  simp only [ha₀,hd₀] at hi
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hi i)
  rw [Finset.sum_add_distrib,codazzi_variation b L hL A B,zero_add] at h
  exact h

/-- Components of the weighted flux in a moving frame. -/
def weightedFlux (M : V →L[ℝ] V) (α : Form V (k+1)) (D : ι → Form V (k+1)) (j : ι) : ℝ :=
  ∑ i, (weightedPair b M (exterior (b j) (D i)) (exterior (b i) α) -
    weightedPair b M (exterior (b j) α) (exterior (b i) (D i)))

theorem weightedFlux_id (α : Form V (k+1)) (D : ι → Form V (k+1)) (j : ι) :
    weightedFlux b (.id ℝ V) α D j = flux b α D j := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [weightedPair_id,weightedPair_id,alternatingFormInner_comm (exterior (b j) (D i)),
    alternatingFormInner_comm (exterior (b j) α)]

/-- Metric, form and first derivative components along curves in each
of the frame directions. At zero the frame is orthonormal. -/
structure ParallelData (α : Form V (k+1)) (D : ι → Form V (k+1))
    (H : ι → ι → Form V (k+1)) where
  metric : ι → ℝ → V →L[ℝ] V
  metricDeriv : ι → V →L[ℝ] V
  value : ι → ℝ → Form V (k+1)
  first : ι → ι → ℝ → Form V (k+1)
  metric_zero : ∀ j, metric j 0 = .id ℝ V
  metric_deriv : ∀ j, HasDerivAt (metric j) (metricDeriv j) 0
  codazzi : ∀ i j, metricDeriv i (b j) = metricDeriv j (b i)
  value_zero : ∀ j, value j 0 = α
  value_deriv : ∀ j, HasDerivAt (value j) (D j) 0
  first_zero : ∀ j i, first j i 0 = D i
  first_deriv : ∀ j i, HasDerivAt (first j i) (H j i) 0

namespace ParallelData

variable {b} {α : Form V (k+1)} {D : ι → Form V (k+1)} {H : ι → ι → Form V (k+1)}
  (P : ParallelData b α D H)

/-- Differentiating this sum at zero takes the trace of the flux
derivative in the parallel frame. -/
def traceCurve (s : ℝ) : ℝ :=
  ∑ j, weightedFlux b (P.metric j s) (P.value j s) (fun i => P.first j i s) j

theorem trace_derivative : HasDerivAt P.traceCurve (divergenceTerms b α D H) 0 := by
  unfold traceCurve weightedFlux divergenceTerms
  rw [show (fun s => ∑ j, ∑ i,
      (weightedPair b (P.metric j s) (exterior (b j) (P.first j i s)) (exterior (b i) (P.value j s))
      - weightedPair b (P.metric j s) (exterior (b j) (P.value j s)) (exterior (b i) (P.first j i s))))
      = (fun s => ∑ i, ∑ j,
      (weightedPair b (P.metric j s) (exterior (b j) (P.first j i s)) (exterior (b i) (P.value j s))
      - weightedPair b (P.metric j s) (exterior (b j) (P.value j s)) (exterior (b i) (P.first j i s)))) from
    funext fun _ => Finset.sum_comm]
  refine HasDerivAt.fun_sum fun i _ => ?_
  have h₁ := contracted_product_rule b P.metric P.metricDeriv P.metric_deriv
    P.metric_zero P.codazzi (a := fun j => P.first j i)
    (d := fun j s => exterior (b i) (P.value j s))
    (fun j => P.first_deriv j i) (fun j => exterior_derivative (b i) (P.value_deriv j))
    (fun j => P.first_zero j i) (fun j => congrArg (exterior (b i)) (P.value_zero j))
  have h₂ := contracted_product_rule b P.metric P.metricDeriv P.metric_deriv
    P.metric_zero P.codazzi (a := P.value) (d := fun j s => exterior (b i) (P.first j i s))
    P.value_deriv (fun j => exterior_derivative (b i) (P.first_deriv j i))
    P.value_zero (fun j => congrArg (exterior (b i)) (P.first_zero j i))
  simp only [Finset.sum_sub_distrib]
  refine (h₁.sub h₂).congr_deriv ?_
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [alternatingFormInner_comm (exterior (b j) (D i)),
    alternatingFormInner_comm (exterior (b j) (H j i)),
    alternatingFormInner_comm (exterior (b j) α),
    alternatingFormInner_comm (exterior (b j) (D j))]
  ring

/-- The divergence formula with both first-order error terms retained. -/
theorem divergence (c : ι → V) (hc : ∀ i j, ⟪b i,c j⟫ = ⟪b j,c i⟫)
    (hH : ∀ j i, H j i - H i j = curvature b c α j i) :
    deriv P.traceCurve 0 = (∑ i, square (D i)) - square (differential b D)
      - square (cotrace b D) + (k+1 : ℝ) * variation b c α := by
  rw [P.trace_derivative.deriv,divergence_identity b c hc α D H hH]

end ParallelData

end

end Dar.Forms
