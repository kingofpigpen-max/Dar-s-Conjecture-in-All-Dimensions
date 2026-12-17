module

public import Dar.ConeLift
public import Mathlib.MeasureTheory.Function.Jacobian

@[expose] public section

/-!
# Change of variables under a homogeneous lift

The boundary map need only be Lipschitz on the source boundary and
differentiable at almost every boundary point. Its homogeneous lift
sends volume null sets to volume null sets.
-/

open Set ConvexBody Filter Topology MeasureTheory
open scoped RealInnerProductSpace Pointwise NNReal
namespace Dar.Boundary
open Competitor

variable {n : ℕ} {K L Y : ConvexBody (E n)} {s : ℝ} {c : ℝ≥0}
  {F : E n → E n} {D : E n → E n →L[ℝ] E n}

theorem coneLift_lipschitz (hi : (0 : E n) ∈ interior (K : Set (E n)))
    (hf : LipschitzOnWith c F (frontier (K : Set (E n))))
    (hm : MapsTo F (frontier (K : Set (E n))) (frontier (L : Set (E n)))) :
    ∃ C, LipschitzOnWith C (coneLift K F) ({0}ᶜ : Set (E n)) := by
  obtain ⟨R,hR⟩ := K.isCompact.isBounded.exists_norm_le
  obtain ⟨S,hS⟩ := L.isCompact.isBounded.exists_norm_le
  obtain ⟨d,hd⟩ := K.convex.lipschitz_gauge (mem_interior_iff_mem_nhds.mp hi)
  let q := gauge (K : Set (E n))
  refine ⟨c * (1 + d * ‖R‖₊) + d * ‖S‖₊,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro a ha b hb
  have ha' := radial_mem_frontier hi ha
  have hb' := radial_mem_frontier hi hb
  have hr := (hR _ (K.isClosed.frontier_subset hb')).trans (Real.le_norm_self R)
  have hs := (hS _ (L.isClosed.frontier_subset (hm hb'))).trans (Real.le_norm_self S)
  have hq : ‖q a-q b‖ ≤ d * dist a b := by rw [←dist_eq_norm]; exact hd.dist_le_mul a b
  have hqa : 0 ≤ q a := gauge_nonneg _
  have h₁ : q a * dist (radial K a) (radial K b) ≤ (1+d*‖R‖) * dist a b := by
    rw [dist_eq_norm,←Real.norm_of_nonneg hqa,←norm_smul,
      smul_sub,show q a • radial K a = a from gauge_radial hi ha,
      add_mul,one_mul]
    have he : a - q a • radial K b = (a-b) - (q a-q b) • radial K b := by
      rw [sub_smul,show q b • radial K b = b from gauge_radial hi hb]; abel
    rw [he]
    refine (norm_sub_le _ _).trans (add_le_add (le_of_eq (dist_eq_norm a b).symm) ?_)
    rw [norm_smul,mul_right_comm (d : ℝ)]
    exact mul_le_mul hq hr (norm_nonneg _) (by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (hf.dist_le_mul _ ha' _ hb') hqa
  change dist (q a • F (radial K a)) (q b • F (radial K b)) ≤ _
  rw [dist_eq_norm,← sub_add_sub_cancel _
    (q a • F (radial K b)),←smul_sub,←sub_smul,NNReal.coe_add,NNReal.coe_mul,
    NNReal.coe_add,NNReal.coe_one,NNReal.coe_mul,NNReal.coe_mul,coe_nnNorm,
    coe_nnNorm,add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul,Real.norm_of_nonneg hqa,←dist_eq_norm]
    refine h₂.trans ?_
    rw [mul_left_comm, mul_assoc (c : ℝ)]
    exact mul_le_mul_of_nonneg_left h₁ c.coe_nonneg
  · rw [norm_smul,mul_right_comm (d : ℝ)]
    exact mul_le_mul hq hs (norm_nonneg _) (by positivity)

variable [NeZero n]

theorem coneLift_null (hi : (0 : E n) ∈ interior (K : Set (E n)))
    (hf : LipschitzOnWith c F (frontier (K : Set (E n))))
    (hm : MapsTo F (frontier (K : Set (E n))) (frontier (L : Set (E n))))
    {S : Set (E n)} (h : volume S = 0) : volume (coneLift K F '' S) = 0 := by
  obtain ⟨_,hl⟩ := coneLift_lipschitz hi hf hm
  have hg := (hl.mono (inter_subset_right (s := S))).addHaar_image_eq_zero
    volume volume le_rfl (measure_mono_null inter_subset_left h)
  refine measure_mono_null ?_ (measure_union_null hg (measure_singleton (coneLift K F 0)))
  rintro _ ⟨x,hx,rfl⟩
  rcases eq_or_ne x 0 with rfl | hne
  · exact Or.inr rfl
  · exact Or.inl ⟨x,⟨hx,hne⟩,rfl⟩

omit [NeZero n] in
private theorem ae_diff_change {G : E n → E n} (hG : Function.Injective G)
    (hN : ∀ S : Set (E n), volume S = 0 → volume (G '' S) = 0)
    (hd : ∀ᵐ a ∂volume.restrict (K : Set (E n)), DifferentiableAt ℝ G a)
    (g : E n → ℝ) :
    (∫ a in G '' (K : Set (E n)), g a) =
      ∫ a in (K : Set (E n)), |(fderiv ℝ G a).det| * g (G a) := by
  rw [ae_restrict_iff' K.isCompact.measurableSet,ae_iff] at hd
  obtain ⟨S,hS,hm,hz⟩ := exists_measurable_superset_of_null hd
  have he : ∀ a ∈ (K : Set (E n)) \ S, HasFDerivWithinAt G (fderiv ℝ G a) ((K : Set (E n)) \ S) a := by
    rintro a ⟨ha,ha'⟩
    have h : DifferentiableAt ℝ G a := by
      by_contra h
      exact ha' (hS (fun hp => h (hp ha)))
    exact h.hasFDerivAt.hasFDerivWithinAt
  have heq := integral_image_eq_integral_abs_det_fderiv_smul volume
    (K.isCompact.measurableSet.diff hm) he hG.injOn g
  rw [image_sdiff hG] at heq
  have he₁ : (G '' (K : Set (E n)) \ G '' S) =ᵐ[volume] (G '' (K : Set (E n))) := by
    filter_upwards [show ∀ᵐ x ∂volume, x ∉ G '' S by rw [ae_iff]; simpa only [not_not,Set.ofPred_mem_eq] using hN S hz] with x hx
    exact and_iff_left hx
  have he₂ : ((K : Set (E n)) \ S) =ᵐ[volume] (K : Set (E n)) := by
    filter_upwards [show ∀ᵐ x ∂volume, x ∉ S by simpa [ae_iff] using hz] with x hx
    exact and_iff_left hx
  rw [← setIntegral_congr_set he₁,← setIntegral_congr_set he₂]
  exact heq


theorem ae_radial_of_ae (hn : 2 ≤ n) (hi : (0 : E n) ∈ interior (K : Set (E n)))
    {p : E n → Prop} (ha : ∀ᵐ x ∂surf K, p x) :
    ∀ᵐ a ∂volume.restrict (K : Set (E n)), p (radial K a) := by
  obtain ⟨S,hS,hm,hz⟩ := exists_measurable_superset_of_null (ae_iff.mp ha)
  have hg : ∀ᵐ x ∂surf K, x ∉ S := by simpa [ae_iff] using hz
  filter_upwards [ae_radial hn hi hm.compl hg] with a ha
  exact of_not_not fun hp => ha (hS hp)

theorem cone_change (hn : 2 ≤ n)
    (hi : (0 : E n) ∈ interior (K : Set (E n))) (hj : (0 : E n) ∈ interior (L : Set (E n)))
    (hs : 0 < s) (he : K = Y+s • unitBall n)
    (hf : LipschitzOnWith c F (frontier (K : Set (E n))))
    (hb : BijOn F (frontier (K : Set (E n))) (frontier (L : Set (E n))))
    (hd : ∀ᵐ x ∂surf K, HasFDerivAt F (D x) x)
    (hp : ∀ᵐ x ∂surf K, ∀ v, ⟪(normal K x).val,D x v⟫ = ⟪(normal K x).val,v⟫)
    (g : E n → ℝ) :
    (∫ a in (L : Set (E n)), g (radial L a)) =
      ∫ a in (K : Set (E n)), |coneCovector K a (F (radial K a)) * (D (radial K a)).det| *
        g (F (radial K a)) := by
  have ha : ∀ᵐ a ∂volume.restrict (K : Set (E n)), a ≠ 0 :=
    ae_restrict_of_ae (by simp [ae_iff])
  have hD := ae_radial_of_ae hn hi hd
  have hd' : ∀ᵐ a ∂volume.restrict (K : Set (E n)), DifferentiableAt ℝ (coneLift K F) a := by
    filter_upwards [ha,hD] with a ha hd
    exact (hasFDerivAt_coneLift hi hs he ha hd).differentiableAt
  have h := ae_diff_change (coneLift_injective hi hj hb)
    (fun _ h => coneLift_null hi hf hb.mapsTo h) hd' (fun a => g (radial L a))
  rw [coneLift_image hi hj hb] at h
  refine h.trans (integral_congr_ae ?_)
  filter_upwards [ha,hD,ae_radial_of_ae hn hi hp] with a ha hd hp
  rw [radial_coneLift hi hj hb.mapsTo ha,det_coneLift hi hs he ha hd hp]

end Dar.Boundary
