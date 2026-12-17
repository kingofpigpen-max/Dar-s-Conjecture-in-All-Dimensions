module

public import Dar.FormLocalMetric
public import Mathlib.Analysis.Calculus.Deriv.Abs

@[expose] public section

/-!
# Smoothness of the local metric

The local pairing, including the volume density, is smooth in the
point and both alternating tensors. Only smoothness away from the
origin is used for the two homogeneous functions.
-/

open Module Metric Filter TauCeti Set MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Dar.Forms

noncomputable section

variable {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup X] [NormedSpace ℝ X]
  {n k : ℕ} (b : OrthonormalBasis (Fin (n+1)) ℝ V)
  {x : X} {M : X → V →L[ℝ] V}

theorem smooth_components (hM : ContDiffAt ℝ ∞ M x) :
    ContDiffAt ℝ ∞ (fun y => (components b (M y)).det) x := by
  have h : ContDiffAt ℝ ∞ (fun y => M y ∘ b) x :=
    contDiffAt_pi.mpr fun i => hM.clm_apply contDiffAt_const
  have he : (fun y => (components b (M y)).det) = chartVolume b ∘ (fun y => M y ∘ b) := by
    funext y
    simp only [Function.comp_apply,chartVolume_pullback,chartVolume_eval,mul_one]
  rw [he]
  exact (chartVolume b).toContinuousMultilinearMap.contDiff.contDiffAt.comp x h

include b in
theorem smooth_determinant (hM : ContDiffAt ℝ ∞ M x) :
    ContDiffAt ℝ ∞ (fun y => (M y).det) x := by
  have he (y : X) : components b (M y) =
      LinearMap.toMatrix b.toBasis b.toBasis (M y).toLinearMap := by
    ext i j
    rw [LinearMap.toMatrix_apply,← Module.Basis.coord_apply,b.toBasis_coord_real]
    rfl
  have h := smooth_components b hM
  simp_rw [he,LinearMap.det_toMatrix] at h
  exact h

omit [FiniteDimensional ℝ V] in
theorem smooth_comp_form {a : X → Form V k}
    (ha : ContDiffAt ℝ ∞ a x) (hM : ContDiffAt ℝ ∞ M x) :
    ContDiffAt ℝ ∞ (fun y => (a y).compContinuousLinearMap (M y)) x :=
  ((ContinuousAlternatingMap.contDiff_compContinuousLinearMapCLM
    (𝕜 := ℝ) (E := V) (F := V) (G := ℝ) (ι := Fin k) ∞).contDiffAt.comp x hM).clm_apply ha

theorem smooth_pair {a c : X → Form V k}
    (hM : ContDiffAt ℝ ∞ M x) (hi : (M x).IsInvertible)
    (ha : ContDiffAt ℝ ∞ a x) (hc : ContDiffAt ℝ ∞ c x) :
    ContDiffAt ℝ ∞ (fun y => weightedPair b (M y) (a y) (c y)) x := by
  let E := (alternatingFormEquiv V k).symm.toLinearMap.toContinuousLinearMap
  have h := E.contDiff.contDiffAt.comp x (smooth_comp_form ha (hM.clm_inverse hi))
  have h' := E.contDiff.contDiffAt.comp x hc
  simp only [weightedPair,alternatingFormInner_apply]
  exact (smooth_components b hM).mul (h.inner ℝ h')

namespace Projective.Pole.Fitted

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [Fact (finrank ℝ W = n+1+1)] {o : Orientation ℝ W (Fin (n+1+1))}
  {u : sphere (0 : W) 1} {F B : W → ℝ} {t : ℝ} {e : Plane n}
  (A : Fitted o u F B t e) (hF : Defining F) (hB : Support B)
  (hs : SmoothAway F) (hb : SmoothAway B)

include hF hB hs hb in
theorem pair_smooth {z : X → Plane n} {a c : X → Form (Plane n) k}
    (hx : z x ∈ A.D.target) (hz : ContDiffAt ℝ ∞ z x)
    (ha : ContDiffAt ℝ ∞ a x) (hc : ContDiffAt ℝ ∞ c x) :
    ContDiffAt ℝ ∞ (fun y => A.pair (z y) (a y) (c y)) x := by
  let b := EuclideanSpace.basisFun (Fin (n+1)) ℝ
  let w := A.D.symm ∘ z
  have hi := A.D.inverse_smooth hx
  have hw : ContDiffAt ℝ ∞ w x := hi.comp x hz
  have hg : ContDiffAt ℝ ∞ (fun y => A.D.forward (z y)) x :=
    ((A.D.smooth _ (A.D.map_target hx)).fderiv_right (m := ∞) (by simp)).comp x hw
  have hd : ContDiffAt ℝ ∞ (fun y => |(fderiv ℝ A.D.symm (z y)).det|) x :=
    (smooth_determinant b ((hi.fderiv_right (m := ∞) (by simp)).comp x hz)).abs
      (A.D.det_ne hx)
  have hf := (smooth_lift o u hs).contDiffAt.comp x hw
  have hm := (hessian_smooth (smooth_lift o u hb).contDiffAt).comp x hw
  have hp := smooth_pair b hm (hessian_invertible (lift_pos o u hB _))
    (smooth_comp_form ha hg) (smooth_comp_form hc hg)
  have he : (fun y => A.pair (z y) (a y) (c y)) =ᶠ[𝓝 x]
      fun y => |(fderiv ℝ A.D.symm (z y)).det| *
        ((F ∘ lift o u) (w y) ^ (k+1) * weightedPair b (hessian (B ∘ lift o u) (w y))
          ((a y).compContinuousLinearMap (A.D.forward (z y)))
          ((c y).compContinuousLinearMap (A.D.forward (z y)))) := by
    filter_upwards [hz.continuousAt.preimage_mem_nhds (A.D.open_target.mem_nhds hx)] with y hy
    have hn : 0 < (F ∘ lift o u) (A.D.symm (z y)) := by
      rw [Function.comp_apply,lift_homogeneous o u hF.homogeneous]
      exact mul_pos (radius_pos o u _) (A.positive _ (A.D.map_target hy))
    rw [pair,chartPair_hessian _ hn.ne']
    rfl
  exact (hd.mul ((hf.pow _).mul hp)).congr_of_eventuallyEq he

open NormedSpace (normalize norm_smul_normalize norm_normalize)

include hF hB hs hb in
theorem pair_bounds (k : ℕ) {K : Set (Plane n)} (hK : IsCompact K) (hi : K ⊆ A.D.target) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ K, ∀ a : Form (Plane n) k,
      A.pair z a a ≤ C * ‖a‖^2 ∧ ‖a‖^2 ≤ C * A.pair z a a := by
  let S := K ×ˢ sphere (0 : Form (Plane n) k) 1
  let Q (x : Plane n × Form (Plane n) k) := A.pair x.1 x.2 x.2
  have hS : IsCompact S := hK.prod (isCompact_sphere _ _)
  have hQ : ContinuousOn Q S := fun x hx =>
    (A.pair_smooth hF hB hs hb (hi hx.1) contDiffAt_fst contDiffAt_snd
      contDiffAt_snd).continuousAt.continuousWithinAt
  have hp : ∀ x ∈ S, 0 < Q x := fun x hx =>
    A.pair_pos hF hB (hi hx.1) (ne_zero_of_mem_unit_sphere ⟨x.2,hx.2⟩)
  obtain ⟨b,hb'⟩ := (hS.image_of_continuousOn hQ).bddAbove
  obtain ⟨c,hc⟩ := (hS.image_of_continuousOn
    (hQ.inv₀ (fun _ hx => (hp _ hx).ne'))).bddAbove
  let C := max 1 (max b c)
  refine ⟨C,lt_of_lt_of_le zero_lt_one (le_max_left _ _),fun z hz a => ?_⟩
  by_cases ha : a = 0
  · subst a
    have hz₀ := A.pair_scale z (0 : Form (Plane n) k) 0
    simp only [smul_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul] at hz₀
    simp [hz₀]
  have hm : (z,normalize a) ∈ S := ⟨hz,mem_sphere_zero_iff_norm.mpr (norm_normalize ha)⟩
  have h₁ : Q (z,normalize a) ≤ C :=
    (hb' (mem_image_of_mem _ hm)).trans ((le_max_left b c).trans (le_max_right _ _))
  have h₂ : (Q (z,normalize a))⁻¹ ≤ C :=
    (hc (mem_image_of_mem _ hm)).trans ((le_max_right b c).trans (le_max_right _ _))
  have h₃ : 1 ≤ C * Q (z,normalize a) := (inv_le_iff_one_le_mul₀ (hp _ hm)).mp h₂
  have he : ‖a‖^2 * Q (z,normalize a) = A.pair z a a := by
    unfold Q
    rw [← A.pair_scale,norm_smul_normalize]
  rw [← he,mul_comm C (‖a‖^2),mul_left_comm C]
  exact ⟨mul_le_mul_of_nonneg_left h₁ (sq_nonneg _),
    le_mul_of_one_le_right (sq_nonneg _) h₃⟩

end Projective.Pole.Fitted

end

end Dar.Forms
