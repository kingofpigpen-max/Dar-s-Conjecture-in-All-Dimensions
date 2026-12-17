module

public import Dar.CurvatureLower

@[expose] public section

/-!
# Uniform contact comparison from the lower estimate for sums

The comparison holds for all normal sets. The contact density is
extended by zero off the strict sector, so the integrated statement
makes no reference to a choice of dominating measure.
-/

open MeasureTheory Set ConvexBody
open scoped Pointwise RealInnerProductSpace

namespace Dar.Boundary
open Competitor Perturbed

variable {n k : ℕ} [NeZero n] {w ε b : ℝ} {K₀ L₀ C₀ K L A B : ConvexBody (E n)}
  {s t : ℝ}

namespace RegularPair

variable (P : RegularPair w ε K₀ L₀)
  {η : Measure (U n)} [IsFiniteMeasure η] {X Y W H : U n → CurvatureOp n k}

theorem interiorArea_le : P.interiorArea ≤ joint P.L := Measure.restrict_le_self

theorem interiorArea_sector (hn : 2 ≤ n) (hw : 1/2 < w) (hw' : w < 1) (hε : 0 < ε) :
    P.interiorArea.restrict (Prod.fst ⁻¹' sectorL P.K P.L P.C) = P.interiorArea := by
  rw [interiorArea,← P.contact_full hn hw hw' hε,
    Measure.restrict_restrict (measurable_fst (measurable_sectorL _ _ _)),inter_self]

theorem curvature_comparison (hn : 2 ≤ n) (hw : 1/2 < w) (hw' : w < 1) (hε : 0 < ε)
    (hlower : SumLower n w) (hb : 0 < b)
    (hfactor : factor w ε K₀ L₀ P.K P.L ≤ b⁻¹)
    (hs : 0 < s) (he : P.K = A+s • unitBall n)
    (ht : 0 < t) (hf : P.L = B+t • unitBall n)
    (hK : (joint P.K).map Prod.fst ≪ η) (hL : (joint P.L).map Prod.fst ≪ η)
    (hZ : (joint (Z ε (P.K+P.L))).map Prod.fst ≪ η)
    {r : ℕ} (hkr : k+r+1 = n) (hr : 0 < r)
    (hx : CurvatureDensity η P.K A k X) (hy : CurvatureDensity η P.L B k Y)
    (hu : Density η P.interiorArea (fun z => curvature B k z.2) W)
    (hh : CurvatureDensity η (Z ε (P.K+P.L)) (P.K+P.L) k H) :
    ∀ᵐ u ∂η, ∀ x : Blade n k, b * ⟪W u x,x⟫ ≤ ⟪X u x,x⟫ := by
  let : Nonempty (U n × E n) := P.nonemptyIndex.map P.label
  have := joint_finite hn ⟨0,P.originK⟩
  have := joint_finite hn ⟨0,P.originL⟩
  have := isFiniteMeasure_of_le _ P.interiorArea_le
  have hac := (Measure.absolutelyContinuous_of_le
    (Measure.map_mono P.interiorArea_le measurable_fst)).trans hL
  have ha : ∀ᵐ z ∂joint P.K, (curvature A k z.2).IsPositive := by
    have hi := P.originK
    rw [he] at hi ⊢
    exact curvature_positive_ae_joint hn hs ⟨0,hi⟩ k
  have hB : ∀ᵐ z ∂joint P.L, (curvature B k z.2).IsPositive := by
    have hi := P.originL
    rw [hf] at hi ⊢
    exact curvature_positive_ae_joint hn ht ⟨0,hi⟩ k
  have hW := hu.restrict measurable_fst (measurable_sectorL P.K P.L P.C)
  rw [P.interiorArea_sector hn hw hw' hε] at hW
  have h := P.curvature_estimates hn hw hw' hε hlower hs he ht hf hK hL hZ hkr hr hx hy hu hh
  filter_upwards [h,hx.positive measurable_fst hK ha,hy.positive measurable_fst hL hB,
    hu.positive measurable_fst hac (ae_mono P.interiorArea_le hB),hu.unique hW]
    with u h he₁ he₂ he₃ hz x
  by_cases hsec : u ∈ sectorL P.K P.L P.C
  · rw [← le_inv_mul_iff₀ hb]
    exact (GeometricMean.comparison hw hw' hε.le P.minimum hkr he₁.toLinearMap
      he₂.toLinearMap he₃.toLinearMap ((h hsec).clear P.minimum) x).trans
        (mul_le_mul_of_nonneg_right hfactor (he₁.inner_nonneg_left x))
  · rw [hz,indicator_of_notMem hsec]
    simpa using he₁.inner_nonneg_left x

/-- Comparison of the projected curvature integrals for every
measurable set and every exterior vector. -/
def Dominates (b : ℝ) (A B : ConvexBody (E n)) (k : ℕ) : Prop :=
  ∀ S : Set (U n), MeasurableSet S → ∀ x : Blade n k,
    b * (∫ z in Prod.fst ⁻¹' S, ⟪curvature B k z.2 x,x⟫ ∂P.interiorArea) ≤
      ∫ z in Prod.fst ⁻¹' S, ⟪curvature A k z.2 x,x⟫ ∂joint P.K

theorem curvature_dominates (hn : 2 ≤ n) (hw : 1/2 < w) (hw' : w < 1) (hε : 0 < ε)
    (hlower : SumLower n w) (hb : 0 < b)
    (hfactor : factor w ε K₀ L₀ P.K P.L ≤ b⁻¹)
    (hs : 0 < s) (he : P.K = A+s • unitBall n)
    (ht : 0 < t) (hf : P.L = B+t • unitBall n) (hk : k < n-1) :
    P.Dominates b A B k := by
  let : Nonempty (U n × E n) := P.nonemptyIndex.map P.label
  have := joint_finite hn ⟨0,P.originK⟩
  have := joint_finite hn ⟨0,P.originL⟩
  have := isFiniteMeasure_of_le _ P.interiorArea_le
  have hi := interior_Z_sum P.originK P.originL ε
  have := joint_finite hn ⟨0,hi⟩
  let η := (joint P.K).map Prod.fst + (joint P.L).map Prod.fst +
    (joint (Z ε (P.K+P.L))).map Prod.fst
  have hK : (joint P.K).map Prod.fst ≪ η :=
    Measure.absolutelyContinuous_of_le (Measure.le_add_right (Measure.le_add_right le_rfl))
  have hL : (joint P.L).map Prod.fst ≪ η :=
    Measure.absolutelyContinuous_of_le (Measure.le_add_right (Measure.le_add_left le_rfl))
  have hZ : (joint (Z ε (P.K+P.L))).map Prod.fst ≪ η :=
    Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  have hac := (Measure.absolutelyContinuous_of_le
    (Measure.map_mono P.interiorArea_le measurable_fst)).trans hL
  have ha : Integrable (fun z => curvature A k z.2) (joint P.K) := by
    have hi := P.originK
    rw [he] at hi ⊢
    exact integrable_curvature_joint hn hs ⟨0,hi⟩ k
  have hb' : Integrable (fun z => curvature B k z.2) (joint P.L) := by
    have hi := P.originL
    rw [hf] at hi ⊢
    exact integrable_curvature_joint hn ht ⟨0,hi⟩ k
  have hσ : 0 < σ ε (P.K+P.L) := by
    cases n with
    | zero => omega
    | succ j => exact mul_pos (sq_pos_of_pos hε) (width_pos (by omega) P.minimum.toNormalized)
  obtain ⟨X,hx⟩ := Over.exists_density (W := CurvatureOp n k) measurable_fst hK ha
  obtain ⟨Y,hy⟩ := Over.exists_density (W := CurvatureOp n k) measurable_fst hL hb'
  obtain ⟨W,hu⟩ := Over.exists_density (W := CurvatureOp n k) measurable_fst hac (hb'.mono_measure P.interiorArea_le)
  obtain ⟨H,hh⟩ := Over.exists_density (W := CurvatureOp n k) measurable_fst hZ
    (integrable_curvature_joint hn hσ ⟨0,hi⟩ k)
  have h := P.curvature_comparison hn hw hw' hε hlower hb hfactor hs he ht hf hK hL hZ
    (r := n-1-k) (by omega) (by omega) hx hy hu hh
  intro S hS x
  rw [← (hu.test x).sets S hS,← (hx.test x).sets S hS,← integral_const_mul]
  exact integral_mono_ae ((hu.test x).target.integrableOn.const_mul b)
    (hx.test x).target.integrableOn (ae_restrict_of_ae (h.mono fun _ h => h x))

end RegularPair

theorem contact_comparison {Q : Bodies n} (hn : 2 ≤ n)
    (hw : 1/2 < w) (hw' : w < 1) (pos : Position Q K₀ L₀ C₀)
    (hp : (model.data w).Minimizer w n Q) (hd : (model.data w).D n < 1)
    (hlower : SumLower n w) :
    ∃ b δ : ℝ, 1 < b ∧ 0 < δ ∧ ∀ ε ∈ Ioo (0:ℝ) δ,
      ∀ P : RegularPair w ε K₀ L₀, ∀ {A B : ConvexBody (E n)} {s t : ℝ},
      0 < s → P.K = A+s • unitBall n → 0 < t → P.L = B+t • unitBall n →
      ∀ k < n-1, P.Dominates b A B k := by
  obtain ⟨b,δ,hb,hδ,h⟩ := factor_bound hn hw hw' pos hp hd
  exact ⟨b,δ,hb,hδ,fun ε hε P _ _ _ _ hs he ht hf _ hk =>
    P.curvature_dominates hn hw hw' hε.1 hlower (by linarith)
      (h ε hε P.K P.L P.minimum).le hs he ht hf hk⟩

end Dar.Boundary
