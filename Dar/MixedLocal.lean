module

public import Dar.Stationarity
public import PaperLib.Geometry.Convex.MixedVolume.MinkowskiPolytope
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

@[expose] public section

/-!
# Locality of mixed area measures

Two support functions that agree on an open set of directions determine
the same exposed faces there. To retain the agreement under approximation,
join each inscribed polytope to a common outer approximation of the
intersection. The facet formula then gives locality for the approximants.
-/

open Metric Filter MeasureTheory Set ConvexBody Topology
open scoped RealInnerProductSpace Pointwise ENNReal

namespace Dar
open Competitor
namespace MixedLocal

variable {n j : ℕ} {X Y : ConvexBody (E n)} {O : Set (U n)}

/-- A contact point for one support function remains a contact point
for the other, by subadditivity in nearby directions. -/
private theorem mem_other (ho : IsOpen O) (he : EqOn (h X) (h Y) O)
    {u : U n} (hu : u ∈ O) {x : E n} (hx : x ∈ X)
    (hc : ⟪x, u.val⟫ = h X u) : x ∈ Y := by
  suffices ConvexBody.singleton x ≤ Y from this (ConvexBody.mem_singleton.mpr rfl)
  apply le_iff_forall_innerSupportFun_sphere_le.mpr
  intro v
  apply innerSupportFun_le_iff.mpr
  intro y hy
  rw [ConvexBody.mem_singleton.mp hy]
  obtain ⟨W, hW, hpre⟩ := isOpen_induced_iff.mp ho
  let f : ℝ → E n := fun t => u.val + t • v.val
  have hf : ContinuousAt f 0 := by unfold f; fun_prop
  have hn : ‖f 0‖ = 1 := by simp [f]
  have hf0 : ContinuousAt (fun t => ‖f t‖⁻¹ • f t) 0 :=
    (hf.norm.inv₀ (by simp [hn])).smul hf
  have hp : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < ‖f t‖ ∧ ‖f t‖⁻¹ • f t ∈ W := by
    refine (hf.norm.eventually (lt_mem_nhds (show 0 < ‖f 0‖ by simp [hn]))).and ?_
    apply hf0.eventually
    apply hW.mem_nhds
    change ‖f 0‖⁻¹ • f 0 ∈ W
    rw [hn, inv_one, one_smul]
    simpa [← hpre, f] using hu
  obtain ⟨t, ht, ht₀, htw⟩ := ((show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin).and
    (hp.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))).exists
  have ht' : 0 < t := ht
  let w : U n := ⟨‖f t‖⁻¹ • f t, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ ht₀.ne'])⟩
  have hw := he (show w ∈ O by rw [← hpre]; exact htw)
  change X.innerSupportFun (‖f t‖⁻¹ • f t) = Y.innerSupportFun (‖f t‖⁻¹ • f t) at hw
  rw [innerSupportFun_smul_of_nonneg _ _ (by positivity),
    innerSupportFun_smul_of_nonneg _ _ (by positivity)] at hw
  have ha := inner_le_innerSupportFun (f t) hx
  rw [mul_left_cancel₀ (by positivity) hw] at ha
  have hb := ha.trans (Y.innerSupportFun_add_le u.val (t • v.val))
  rw [innerSupportFun_smul_of_nonneg _ _ ht'.le, show f t = u.val + t • v.val from rfl, inner_add_right,
    real_inner_smul_right, hc, he hu] at hb
  exact le_of_mul_le_mul_left (le_of_add_le_add_left hb) ht'


private theorem shadows (ho : IsOpen O) (he : EqOn (h X) (h Y) O)
    {u : U n} (hu : u ∈ O) : Convex.facetShadow u.val (↑X : Set (E n)) =
      Convex.facetShadow u.val (↑Y : Set (E n)) := by
  have hn := mem_sphere_zero_iff_norm.mp u.property
  ext y
  rw [Convex.mem_facetShadow_convexBody_iff hn, Convex.mem_facetShadow_convexBody_iff hn]
  have hy := Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.property
  have ha (Z : ConvexBody (E n)) : ⟪(y.val + Z.innerSupportFun u.val • u.val), u.val⟫ = h Z u := by
    rw [inner_add_left, hy, zero_add, real_inner_smul_left, real_inner_self_eq_norm_sq,
      hn, one_pow, mul_one]
    rfl
  have e : X.innerSupportFun u.val = Y.innerSupportFun u.val := he hu
  constructor
  · intro hx
    rw [← e]
    exact mem_other ho he hu hx (ha X)
  · intro hy'
    rw [e]
    exact mem_other ho he.symm hu hy' (ha Y)

private theorem inter_body (ho : IsOpen O) (hne : O.Nonempty) (he : EqOn (h X) (h Y) O) :
    ∃ Z : ConvexBody (E n), Z ≤ X ∧ Z ≤ Y ∧ EqOn (h Z) (h X) O := by
  obtain ⟨v, hv⟩ := hne
  obtain ⟨x, hx, hc⟩ := X.exists_mem_inner_eq_innerSupportFun v.val
  let Z : ConvexBody (E n) := ⟨(X : Set (E n)) ∩ Y, X.convex.inter Y.convex,
    X.isCompact.inter_right Y.isCompact.isClosed, ⟨x, hx, mem_other ho he hv hx hc⟩⟩
  have hz : Z ≤ X := inter_subset_left
  refine ⟨Z, hz, inter_subset_right, ?_⟩
  intro u hu
  apply le_antisymm (le_iff_forall_innerSupportFun_sphere_le.mp hz u)
  obtain ⟨y, hy, ha⟩ := X.exists_mem_inner_eq_innerSupportFun u.val
  exact ha.ge.trans (inner_le_innerSupportFun u.val
    (show y ∈ Z from ⟨hy, mem_other ho he hu hy ha⟩))


private theorem near_of_support_le {ε : ℝ} (hε : 0 < ε)
    (he : ∀ u, h X u ≤ h Y u + ε) :
    ∀ x ∈ (X : Set (E n)), ∃ y ∈ (Y : Set (E n)), dist x y ≤ ε := by
  have hi : X ≤ Y + ε • unitBall n := by
    apply le_iff_forall_innerSupportFun_sphere_le.mpr
    intro u
    rw [innerSupportFun_add, innerSupportFun_smul hε.le, innerSupportFun_unitBall,
      mem_sphere_zero_iff_norm.mp u.property, mul_one]
    exact he u
  intro x hx
  have hx' : x ∈ (↑(Y + ε • unitBall n) : Set (E n)) := hi hx
  rw [coe_add, coe_smul] at hx'
  obtain ⟨y, hy, _, ⟨z, hz, rfl⟩, rfl⟩ := hx'
  refine ⟨y, hy, ?_⟩
  change dist (y + ε • z) y ≤ ε
  rw [add_comm, dist_add_self_left, norm_smul, Real.norm_of_nonneg hε.le]
  exact mul_le_of_le_one_right hε.le (mem_unitBall.mp hz)

/-- Join an inscribed polytope with the common outer polytope. -/
private theorem join_approx {A Z : ConvexBody (E n)} {ε : ℝ} (hε : 0 < ε)
    (hz : Convex.IsPolytope (Z : Set (E n))) (ha : A ≤ X)
    (hez : EqOn (h A) (h X) O) (hl : A ≤ Z)
    (hu : Z ≤ A + ε • unitBall n) :
    ∃ P : ConvexBody (E n), Convex.IsPolytope (P : Set (E n)) ∧ dist P X ≤ ε ∧
      EqOn (h P) (h Z) O := by
  classical
  obtain ⟨Q, hq, hsub, hd⟩ := Convex.exists_polytope_subset_dist_le X hε
  have hq' := le_iff_forall_innerSupportFun_sphere_le.mp (show Q ≤ X from hsub)
  refine ⟨Q.convexJoin Z, ?_, ?_, ?_⟩
  · obtain ⟨F, hf⟩ := hq
    obtain ⟨G, hg⟩ := hz
    refine ⟨F ∪ G, ?_⟩
    rw [Finset.coe_union, coe_convexJoin, ← hf, ← hg, convexHull_convexHull_union_left,
      convexHull_convexHull_union_right]
  · refine hausdorffDist_le_of_mem_dist hε.le (near_of_support_le (X := Q.convexJoin Z)
      (Y := X) hε ?_) (near_of_support_le (X := X) (Y := Q.convexJoin Z) hε ?_)
    · intro u
      unfold h
      rw [innerSupportFun_convexJoin]
      apply max_le ((hq' u).trans (le_add_of_nonneg_right hε.le))
      have hzu := le_iff_forall_innerSupportFun_sphere_le.mp hu u
      rw [innerSupportFun_add, innerSupportFun_smul hε.le, innerSupportFun_unitBall,
        mem_sphere_zero_iff_norm.mp u.property, mul_one] at hzu
      exact hzu.trans (add_le_add_left (le_iff_forall_innerSupportFun_sphere_le.mp ha u) ε)
    · intro u
      unfold h
      rw [innerSupportFun_convexJoin]
      have hqε := (abs_le.mp ((abs_innerSupportFun_sphere_sub_le_dist Q X u).trans hd)).1
      linarith [le_max_left (Q.innerSupportFun u.val) (Z.innerSupportFun u.val)]
  · intro u hu'
    unfold h
    rw [innerSupportFun_convexJoin, max_eq_right]
    exact (hq' u).trans ((hez hu').ge.trans (le_iff_forall_innerSupportFun_sphere_le.mp hl u))

private theorem pair_approx (ho : IsOpen O) (hne : O.Nonempty)
    (he : EqOn (h X) (h Y) O) {ε : ℝ} (hε : 0 < ε) :
    ∃ P Q : ConvexBody (E n), Convex.IsPolytope (P : Set (E n)) ∧
      Convex.IsPolytope (Q : Set (E n)) ∧ dist P X ≤ ε ∧ dist Q Y ≤ ε ∧
      EqOn (h P) (h Q) O := by
  obtain ⟨A, hax, hay, hae⟩ := inter_body ho hne he
  obtain ⟨Z, hz, hu, hd⟩ := Convex.exists_polytope_subset_dist_le (A + ε • unitBall n) hε
  have hl : A ≤ Z := by
    apply le_iff_forall_innerSupportFun_sphere_le.mpr
    intro u
    have hzu := (abs_le.mp ((abs_innerSupportFun_sphere_sub_le_dist _ _ u).trans hd)).1
    rw [innerSupportFun_add, innerSupportFun_smul hε.le, innerSupportFun_unitBall,
      mem_sphere_zero_iff_norm.mp u.property, mul_one] at hzu
    linarith
  obtain ⟨P, hp, hdP, heP⟩ := join_approx hε hz hax hae hl hu
  obtain ⟨Q, hq, hdQ, heQ⟩ := join_approx hε hz hay (hae.trans he) hl hu
  exact ⟨P, Q, hp, hq, hdP, hdQ, heP.trans heQ.symm⟩


open Convex

variable {P Q : Fin j → ConvexBody (E (j + 1))} {W : Set (U (j + 1))}

private theorem finite_support (hp : ∀ k, IsPolytope (P k : Set (E (j + 1)))) :
    ∃ S : Finset (U (j + 1)), ∀ᵐ u ∂mixedSurfaceAreaMeasure P, u ∈ S := by
  classical
  obtain ⟨S, hs⟩ := exists_finset_mixedSurfaceAreaMeasure_polytope_eq_sum_dirac P hp
  refine ⟨S, ?_⟩
  rw [hs, ae_iff, sum_apply]
  refine Finset.sum_eq_zero fun u hu => ?_
  have hm : MeasurableSet {a | a ∉ S} := S.finite_toSet.measurableSet.compl
  rw [smul_apply, Measure.dirac_apply' _ hm]
  simp [hu]

private theorem poly_integral (hp : ∀ k, IsPolytope (P k : Set (E (j + 1))))
    (hq : ∀ k, IsPolytope (Q k : Set (E (j + 1)))) (ho : IsOpen W)
    (he : ∀ k, EqOn (h (P k)) (h (Q k)) W)
    (f : C(U (j + 1), ℝ)) (hf : ∀ u ∉ W, f u = 0) :
    ∫ u, f u ∂mixedSurfaceAreaMeasure P = ∫ u, f u ∂mixedSurfaceAreaMeasure Q := by
  classical
  obtain ⟨S, hs⟩ := finite_support hp
  obtain ⟨T, ht⟩ := finite_support hq
  let V := S ∪ T
  have hS : ∀ᵐ u ∂mixedSurfaceAreaMeasure P, u ∈ (V : Set _) :=
    hs.mono fun _ hu => Finset.mem_union_left _ hu
  have hT : ∀ᵐ u ∂mixedSurfaceAreaMeasure Q, u ∈ (V : Set _) :=
    ht.mono fun _ hu => Finset.mem_union_right _ hu
  rw [← Measure.restrict_eq_self_of_ae_mem hS, ← Measure.restrict_eq_self_of_ae_mem hT,
    setIntegral_finset V ((f.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).integrableOn),
    setIntegral_finset V ((f.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).integrableOn)]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hu : u ∈ W
  · have hn := mem_sphere_zero_iff_norm.mp u.property
    have hface (k : Fin j) : facetBody hn (P k) = facetBody hn (Q k) := by
      apply ConvexBody.ext
      rw [coe_facetBody, coe_facetBody, shadows ho (he k) hu]
    simp_rw [measureReal_def, mixedSurfaceAreaMeasure_polytope_singleton P hp,
      mixedSurfaceAreaMeasure_polytope_singleton Q hq, hface]
  · simp [hf u hu]

theorem mixed_bridge (B : Fin j → ConvexBody (E (j + 1))) :
    mixedAreaMeasure (n := j + 1) B = mixedSurfaceAreaMeasure B := by
  refine mixedSurfaceAreaMeasure_unique B _ fun L => ?_
  have hint := mixedVolume_eq_inv_mul_integral_mixedAreaMeasure (Nat.le_add_left 1 j) L B
  rw [consBody_eq_finCons, mixedVolume_eq_convex_mixedVolume, Nat.cast_add, Nat.cast_one] at hint
  rw [← hint]
  congr 1
  funext k
  exact Fin.cases rfl (fun _ => rfl) k


private theorem cont_test (f : C(U (j + 1), ℝ)) :
    Continuous (fun B : Fin j → ConvexBody (E (j + 1)) =>
      ∫ u, f u ∂mixedSurfaceAreaMeasure B) := by
  simp_rw [← mixed_bridge]
  exact continuous_integral_mixedAreaMeasure (n := j + 1) f

private theorem integral_eq (ho : IsOpen W) (hne : W.Nonempty)
    (he : ∀ k, EqOn (h (P k)) (h (Q k)) W)
    (f : C(U (j + 1), ℝ)) (hf : ∀ u ∉ W, f u = 0) :
    ∫ u, f u ∂mixedSurfaceAreaMeasure P = ∫ u, f u ∂mixedSurfaceAreaMeasure Q := by
  choose A B hA hB hdA hdB heq using fun m : ℕ => fun k =>
    pair_approx ho hne (he k) (ε := ((m : ℝ) + 1)⁻¹) (by positivity)
  have ha : Tendsto A atTop (𝓝 P) := tendsto_pi_nhds.mpr fun k =>
    tendsto_of_dist_le_inv_nat _ _ fun m => hdA m k
  have hb : Tendsto B atTop (𝓝 Q) := tendsto_pi_nhds.mpr fun k =>
    tendsto_of_dist_le_inv_nat _ _ fun m => hdB m k
  have h₁ := ((cont_test f).tendsto P).comp ha
  have h₂ := ((cont_test f).tendsto Q).comp hb
  exact tendsto_nhds_unique (h₁.congr (fun m =>
    poly_integral (hA m) (hB m) ho (heq m) f hf)) h₂


open HasOuterApproxClosed

private theorem restrict_eq {μ ν : Measure (U n)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (ho : IsOpen O)
    (hi : ∀ f : C(U n, ℝ), (∀ u ∉ O, f u = 0) → ∫ u, f u ∂μ = ∫ u, f u ∂ν) :
    μ.restrict O = ν.restrict O := by
  classical
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have hc := ho.isClosed_compl
  let g (k : ℕ) : C(U n, ℝ) :=
    ⟨fun u => (1 - (hc.apprSeq k u : ℝ)) * f u,
      (continuous_const.sub (NNReal.continuous_coe.comp (hc.apprSeq k).continuous)).mul
        f.continuous⟩
  have hg (k : ℕ) (u : U n) (hu : u ∉ O) : g k u = 0 := by
    simp [g, apprSeq_apply_eq_one hc k hu]
  have lim (σ : Measure (U n)) [IsFiniteMeasure σ] :
      Tendsto (fun k => ∫ u, g k u ∂σ) atTop (𝓝 (∫ u in O, f u ∂σ)) := by
    rw [← integral_indicator ho.measurableSet]
    refine tendsto_integral_of_dominated_convergence (fun u => ‖f u‖)
      (fun k => (g k).continuous.aestronglyMeasurable)
      (f.continuous.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun k => Eventually.of_forall fun u => ?_) (Eventually.of_forall fun u => ?_)
    · have hle : (hc.apprSeq k u : ℝ) ≤ 1 := NNReal.coe_le_coe.mpr (apprSeq_apply_le_one hc k u)
      change ‖(1 - (hc.apprSeq k u : ℝ)) * f u‖ ≤ ‖f u‖
      rw [norm_mul, Real.norm_of_nonneg (sub_nonneg.mpr hle)]
      exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (by positivity))
    · by_cases hu : u ∈ O
      · have ht := tendsto_pi_nhds.mp (tendsto_apprSeq hc) u
        have ht' : Tendsto (fun k => (hc.apprSeq k u : ℝ)) atTop (𝓝 0) := by
          simpa [hu, Function.comp_def] using (NNReal.continuous_coe.tendsto _).comp ht
        simpa [hu, g] using ((tendsto_const_nhds (x := (1 : ℝ))).sub ht').mul
          (tendsto_const_nhds (x := f u))
      · simp [hu, hg]
  exact tendsto_nhds_unique ((lim μ).congr fun k => hi (g k) (hg k)) (lim ν)

end MixedLocal

open Convex

variable {j : ℕ} {X Y : ConvexBody (E (j + 1))} {O : Set (U (j + 1))}

/-- Locality of the mixed area measure, simultaneously in all its arguments. -/
theorem mixedArea_local_all {P Q : Fin j → ConvexBody (E (j + 1))}
    (ho : IsOpen O) (he : ∀ k, EqOn (h (P k)) (h (Q k)) O) :
    (mixedSurfaceAreaMeasure P).restrict O = (mixedSurfaceAreaMeasure Q).restrict O := by
  rcases O.eq_empty_or_nonempty with rfl | hne
  · simp
  exact MixedLocal.restrict_eq ho (MixedLocal.integral_eq ho hne he)

/-- Locality in one specified argument of the mixed area measure. -/
theorem mixedArea_local (B : Fin j → ConvexBody (E (j + 1))) (i : Fin j)
    (ho : IsOpen O) (he : EqOn (h X) (h Y) O) :
    (mixedSurfaceAreaMeasure (Function.update B i X)).restrict O =
      (mixedSurfaceAreaMeasure (Function.update B i Y)).restrict O := by
  apply mixedArea_local_all ho
  intro k
  by_cases hk : k = i
  · simpa [hk] using he
  · simp [hk, EqOn]

/-- Locality of the usual area measures in the notation of the variational argument. -/
theorem area_local (hX : 0 ∈ interior (X : Set (E (j + 1))))
    (hY : 0 ∈ interior (Y : Set (E (j + 1)))) (ho : IsOpen O)
    (he : EqOn (h X) (h Y) O) : (area X).restrict O = (area Y).restrict O := by
  unfold area
  rw [lpSurfaceAreaMeasure_one_eq_areaMeasure (Nat.succ_pos j) X hX,
    lpSurfaceAreaMeasure_one_eq_areaMeasure (Nat.succ_pos j) Y hY,
    areaMeasure_eq_mixedSurfaceAreaMeasure, areaMeasure_eq_mixedSurfaceAreaMeasure]
  exact mixedArea_local_all ho fun _ => he

end Dar
