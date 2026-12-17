module

public import Dar.NormalBound
public import Dar.CurvatureEstimate

@[expose] public section

/-!
# The upper curvature bound over the sphere

The common sum kernel is based at the supporting point of the
unregularized sum. Restore the normal offset before integrating its
curvature. The right contact kernel accounts for the term to be
subtracted from the second argument of the geometric mean.
-/

open MeasureTheory Set ConvexBody
open scoped Pointwise RealInnerProductSpace

namespace Dar.Boundary.RegularPair
open Competitor Perturbed Coupling

variable {n k : ℕ} [NeZero n] {w ε : ℝ} {K₀ L₀ K L : ConvexBody (E n)}
  {s t : ℝ} (P : RegularPair w ε K₀ L₀)

noncomputable def restore (i : P.Index) : U n × E n :=
  ((P.label i).1,(P.label i).2 + σ ε (P.K+P.L) • (P.label i).1.val)

theorem continuous_restore : Continuous P.restore :=
  P.label_continuous.fst.prodMk (P.label_continuous.snd.add
    ((continuous_const (y := σ ε (P.K+P.L))).smul (continuous_subtype_val.comp P.label_continuous.fst)))

theorem map_restore (hn : 2 ≤ n) :
    P.ΛD.map P.restore = ENNReal.ofReal (volume.real (Z ε (P.K+P.L) : Set (E n)))⁻¹ •
      joint (Z ε (P.K+P.L)) := by
  let f (z : U n × E n) := (z.1,z.2 + σ ε (P.K+P.L) • z.1.val)
  have hf : Measurable f := by unfold f; fun_prop
  change P.ΛD.map (f ∘ P.label) = _
  rw [← Measure.map_map hf P.label_continuous.measurable,P.map_ΛD hn,Measure.map_smul _ hf.aemeasurable,
    shifted,Measure.map_map hf (continuous_unshift _).measurable]
  have he : f ∘ unshift (σ ε (P.K+P.L)) = id := by ext z <;> simp [f,unshift]
  rw [he,Measure.map_id]

variable {η : Measure (U n)} [IsFiniteMeasure η] {X Y W H : U n → CurvatureOp n k}

theorem curvature_upper_forms (hn : 2 ≤ n) (hw : 1/2 < w) (hw' : w < 1) (hε : 0 < ε)
    (hs : 0 < s) (he : P.K = K+s • unitBall n)
    (ht : 0 < t) (hf : P.L = L+t • unitBall n)
    (hZ : (joint (Z ε (P.K+P.L))).map Prod.fst ≪ η)
    (hx : Density η (joint P.K) (fun z => curvature K k z.2) X)
    (hy : Density η (joint P.L) (fun z => curvature L k z.2) Y)
    (hu : Density η P.ξ (fun z => curvature L k z.2) W)
    (hh : Density η (joint (Z ε (P.K+P.L))) (fun z => curvature (P.K+P.L) k z.2) H) :
    ∀ᵐ u ∂η, (∀ x : Blade n k, P.delta * ⟪W u x,x⟫ ≤
      P.alpha / volume.real (P.L : Set (E n)) * ⟪Y u x,x⟫) ∧
      ∀ x : Blade n k, (volume.real (Z ε (P.K+P.L) : Set (E n)))⁻¹ * ⟪H u x,x⟫ ≤
        (c w)^k * GeometricMean.mean (1-w)
          (fun y => P.alpha / volume.real (P.K : Set (E n)) * ⟪X u y,y⟫)
          (fun y => P.alpha / volume.real (P.L : Set (E n)) * ⟪Y u y,y⟫ -
            P.delta * ⟪W u y,y⟫) x := by
  let := P.finite_ΛD hn
  obtain ⟨D⟩ := P.decomposition hn hw hε.le
  have hπ := P.label_continuous.measurable
  have ha := (P.alpha_pos hw hε.le).le
  have hA : ∀ᵐ i ∂P.τK, (curvature K k (P.label i).2).IsPositive := by
    apply ae_of_ae_map hπ.aemeasurable (p := fun z => (curvature K k z.2).IsPositive)
    rw [P.map_τK hn]
    apply Measure.ae_smul_measure
    have hi := P.originK
    rw [he] at hi ⊢
    exact curvature_positive_ae_joint hn hs ⟨0,hi⟩ k
  have hB : ∀ᵐ i ∂P.τL, (curvature L k (P.label i).2).IsPositive := by
    apply ae_of_ae_map hπ.aemeasurable (p := fun z => (curvature L k z.2).IsPositive)
    rw [P.map_τL hn]
    apply Measure.ae_smul_measure
    have hi := P.originL
    rw [hf] at hi ⊢
    exact curvature_positive_ae_joint hn ht ⟨0,hi⟩ k
  have hac : P.ΛD.map (Prod.fst ∘ P.label) ≪ η := by
    change P.ΛD.map (Prod.fst ∘ P.restore) ≪ η
    rw [← Measure.map_map measurable_fst P.continuous_restore.measurable,P.map_restore hn,
      Measure.map_smul _ measurable_fst.aemeasurable]
    exact hZ.smul_left _
  have hz := Over.conditional_bound (p := 1-w) ⟨by linarith,by linarith⟩
    (pow_pos (c_pos hw hw') k).le (measurable_fst.comp hπ) hac
    (hx.pull measurable_fst hπ (div_nonneg ha measureReal_nonneg) (P.map_τK hn))
    (hy.pull measurable_fst hπ (div_nonneg ha measureReal_nonneg) (P.map_τL hn))
    (hu.pull measurable_fst hπ (P.delta_pos hw).le (P.map_ΛL hn))
    (hh.pull measurable_fst P.continuous_restore.measurable
      (inv_nonneg.mpr measureReal_nonneg) (P.map_restore hn))
    hA hB ((Measure.le_add_left le_rfl).trans D.boundLeft) D.boundRight
    D.normalRight D.normalSumLeft D.normalSumRight (P.curvature_right D hn ht hf k)
    ((P.curvature_sum_bound D hn ⟨by linarith,hw'⟩ hε hs he ht hf k).mono
      fun _ h x => (h x).2.2)
  have test (a : ℝ) (F : CurvatureOp n k) (x : Blade n k) :
      ⟪(a • F) x,x⟫ = a * ⟪F x,x⟫ := real_inner_smul_left (F x) x a
  simpa only [test] using hz

private theorem positive_difference {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {A B : V →L[ℝ] V} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : A.IsPositive) (hB : B.IsPositive)
    (hle : ∀ v : V, b * ⟪B v,v⟫ ≤ a * ⟪A v,v⟫) :
    (a • A.toLinearMap - b • B.toLinearMap).IsPositive := by
  have h₁ := hA.toLinearMap.smul_of_nonneg ha
  have h₂ := hB.toLinearMap.smul_of_nonneg hb
  rw [LinearMap.isPositive_iff]
  refine ⟨h₁.isSymmetric.sub h₂.isSymmetric,fun v => ?_⟩
  rw [LinearMap.sub_apply,inner_sub_left,LinearMap.smul_apply,LinearMap.smul_apply,
    real_inner_smul_left,real_inner_smul_left]
  exact sub_nonneg.mpr (hle v)

theorem curvature_upper (hn : 2 ≤ n) (hw : 1/2 < w) (hw' : w < 1) (hε : 0 < ε)
    (hs : 0 < s) (he : P.K = K+s • unitBall n)
    (ht : 0 < t) (hf : P.L = L+t • unitBall n)
    (hL : (joint P.L).map Prod.fst ≪ η)
    (hZ : (joint (Z ε (P.K+P.L))).map Prod.fst ≪ η)
    (hx : Density η (joint P.K) (fun z => curvature K k z.2) X)
    (hy : Density η (joint P.L) (fun z => curvature L k z.2) Y)
    (hu : Density η P.ξ (fun z => curvature L k z.2) W)
    (hh : Density η (joint (Z ε (P.K+P.L))) (fun z => curvature (P.K+P.L) k z.2) H) :
    ∀ᵐ u ∂η, ((P.alpha / volume.real (P.L : Set (E n))) • (Y u).toLinearMap -
      P.delta • (W u).toLinearMap).IsPositive ∧
      ∀ x : Blade n k, (volume.real (Z ε (P.K+P.L) : Set (E n)))⁻¹ * ⟪H u x,x⟫ ≤
        (c w)^k * GeometricMean.mean (1-w)
          (fun y => P.alpha / volume.real (P.K : Set (E n)) * ⟪X u y,y⟫)
          (fun y => P.alpha / volume.real (P.L : Set (E n)) * ⟪Y u y,y⟫ -
            P.delta * ⟪W u y,y⟫) x := by
  let : Nonempty (U n × E n) := P.nonemptyIndex.map P.label
  have := joint_finite hn ⟨0,P.originL⟩
  have := isFiniteMeasure_of_le _ (P.contact_le_right hn)
  have hac := (Measure.absolutelyContinuous_of_le
    (Measure.map_mono (P.contact_le_right hn) measurable_fst)).trans hL
  have hb : ∀ᵐ z ∂joint P.L, (curvature L k z.2).IsPositive := by
    have hi := P.originL
    rw [hf] at hi ⊢
    exact curvature_positive_ae_joint hn ht ⟨0,hi⟩ k
  filter_upwards [P.curvature_upper_forms hn hw hw' hε hs he ht hf hZ hx hy hu hh,
    hy.positive measurable_fst hL hb,
    hu.positive measurable_fst hac (ae_mono (P.contact_le_right hn) hb)] with u h hY hU
  exact ⟨positive_difference (div_nonneg (P.alpha_pos hw hε.le).le measureReal_nonneg)
    (P.delta_pos hw).le hY hU h.1,h.2⟩

end Dar.Boundary.RegularPair
