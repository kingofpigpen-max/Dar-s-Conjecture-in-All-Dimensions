module

public import Dar.FormChartOutput
public import Dar.FormChartExtension

@[expose] public section

/-!
# Localizing fields by the input partition

Multiplication by a partition function is a contraction in the
integral norm. Its image lies where the output cutoff equals one.
Although the partition is only required on the closed level, the
sum of the operators on the completed space is the identity.
-/

open Module Metric Filter TauCeti Set MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Dar.Forms.Projective.Pole.ChartCover

noncomputable section

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {n k : ℕ} [Fact (finrank ℝ W = n+1+1)] {o : Orientation ℝ W (Fin (n+1+1))}
  {F B H Z : W → ℝ} {t p : ℝ} {e : Plane n}
  (D : ChartCover o F B t e)

def weight (i : D.family) (k : ℕ) : fields W n k →ₗ[ℝ] fields W n k where
  toFun a := ⟨fun v => D.w i v • a.val v,IsSmoothForm.fun_smul a.prop
    ((D.w i).contMDiff.of_le (by simp))⟩
  map_add' a b := by
    apply Subtype.ext
    exact funext fun v => smul_add (D.w i v) (a.val v) (b.val v)
  map_smul' c a := by
    apply Subtype.ext
    exact funext fun v => smul_comm (D.w i v) c (a.val v)

theorem pull_weight (i : D.family) (a : fields W n k)
    (g : Plane n → sphere (0 : W) 1) (z : Plane n) :
    parameterPull g (D.weight i k a).val z = D.w i (g z) • parameterPull g a.val z := by
  ext w
  rw [ContinuousAlternatingMap.smul_apply]
  unfold parameterPull
  erw [mpullback_apply,mpullback_apply]
  rfl

theorem cutoff_weight (i : D.family) (v : sphere (0 : W) 1) :
    i.val.C.θ (i.val.A.read v) * D.w i v = D.w i v := by
  by_cases h : v ∈ tsupport (D.w i)
  · rw [(D.on_support i h).2,one_mul]
  · rw [image_eq_zero_of_notMem_tsupport h,mul_zero]

theorem localized_weight (i : D.family) (a : fields W n k) :
    D.weight i k a ∈ i.val.A.localized (tsupport i.val.C.θ) k := by
  constructor
  · intro v hv
    have hm : v ∉ tsupport (D.w i) := fun h => hv (D.on_support i h).1
    change D.w i v • a.val v = 0
    rw [image_eq_zero_of_notMem_tsupport hm,zero_smul]
  · intro z hz h
    have hm : i.val.A.param z ∉ tsupport (D.w i) := by
      intro h'
      have he := (D.on_support i h').2
      rw [i.val.A.read_param hz.1,image_eq_zero_of_notMem_tsupport h] at he
      exact zero_ne_one he
    rw [D.pull_weight,image_eq_zero_of_notMem_tsupport hm,zero_smul]

theorem weight_self (i : D.family) (a : fields W n k) (v : sphere (0 : W) 1) :
    fieldPair o F B (D.weight i k a).val (D.weight i k a).val v =
      (D.w i v)^2 * fieldPair o F B a.val a.val v := by
  have he : center o (D.weight i k a).val v = D.w i v • center o a.val v := by
    simpa only [center,ψ_zero] using D.pull_weight i a (ψ o v) 0
  rw [fieldPair,fieldPair,he,centerPair,centerPair,chartPair,chartPair,
    Projective.pair_scale,mul_div_assoc]

variable [MeasurableSpace W] [BorelSpace W] (hF : Defining F) (hB : Support B) (ht : 0 < t)

include hF hB ht in
theorem weight_le (i : D.family) (a : fields W n k) :
    fieldIntegral o F B t (D.weight i k a) (D.weight i k a) ≤ fieldIntegral o F B t a a := by
  exact setIntegral_mono_on
    (fieldPair_integrable o hF hB ht (D.weight i k a).prop (D.weight i k a).prop)
    (fieldPair_integrable o hF hB ht a.prop a.prop)
    (measurableSet_lt measurable_const (hF.onSphere_smooth (n := n)).continuous.measurable)
    (fun v hv => (D.weight_self i a v).le.trans (mul_le_of_le_one_left
      (center_nonneg o hF hB (ht.trans hv) _) (pow_le_one₀ (D.w.nonneg i v) (D.w.le_one i v))))

variable (hH : Support H) (hZ : Support Z) (hp : p ∈ Icc (0 : ℝ) 1)
  (U : ChartCover o (Z-H) (H + p • (Z-H)) t e)

theorem weight_operator (k : ℕ) (i : U.family) :
    let X := integralSpace o k hH hZ hp ht
    ∃ R : X.Space →L[ℝ] X.Space, ∀ a : sections W n k,
      R (X.embed a) = X.embed (U.weight i (k+1) a) := by
  intro X
  let L : sections W n k →ₗ[ℝ] X.Space := X.embed.comp (U.weight i (k+1))
  refine X.exists_restriction L ⟨1,zero_lt_one,fun a => ?_⟩
  change ‖X.embed (U.weight i (k+1) a)‖^2 ≤ 1 * actionIntegral o H Z t a.val p
  have h := U.weight_le (hH.difference hZ) (hH.segment hZ hp) ht i (k := k+1) a
  exact (X.action (U.weight i (k+1) a)).le.trans
    ((fieldIntegral_self o ht hH hZ (p := p) (k := k) (U.weight i (k+1) a)).ge.trans
      (h.trans (((fieldIntegral_self o ht hH hZ (p := p) a).trans (one_mul _).symm).le)))

end

end Dar.Forms.Projective.Pole.ChartCover
