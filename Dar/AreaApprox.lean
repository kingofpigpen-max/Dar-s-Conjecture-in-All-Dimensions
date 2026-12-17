module

public import Dar.Stationarity
public import PaperLib.Geometry.Convex.MixedVolume.MinkowskiPolytope
public import PaperLib.Geometry.Convex.Blaschke
import TauCeti.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

@[expose] public section

/-!
# Approximation by prescribed facet areas

A sequence of finite balanced spanning measures with finite support
converging weakly to the surface area measure of a convex body can
be realized by polytopes converging to that body in the Hausdorff metric.
-/

open Metric Filter MeasureTheory Set ConvexBody Topology
open scoped RealInnerProductSpace Pointwise ENNReal

namespace Dar
open Competitor

variable {n : ℕ} {K : ConvexBody (E n)}

namespace AreaApprox

private theorem atom_pos {σ : Measure (U n)} (hf : σ.support.Finite)
    {u : U n} (hu : u ∈ σ.support) : 0 < σ {u} := by
  have ho := (hf.sdiff (t := ({u} : Set (U n)))).isClosed.isOpen_compl
  have hp : 0 < σ (σ.support \ {u})ᶜ :=
    (Measure.mem_support_iff_forall u).mp hu _ (ho.mem_nhds (by simp))
  refine hp.trans_eq (measure_congr ?_)
  filter_upwards [show ∀ᵐ x ∂σ, x ∈ σ.support from Measure.support_mem_ae] with x hx
  simp [hx]

private theorem translate_poly {P : ConvexBody (E n)}
    (hp : Convex.IsPolytope (P : Set (E n))) (v : E n) :
    Convex.IsPolytope (↑(v +ᵥ P) : Set (E n)) := by
  rw [coe_vadd]
  have he : (fun x => x + v) '' (P : Set (E n)) = v +ᵥ (P : Set (E n)) := by
    change _ = (fun x => v + x) '' _
    simp only [add_comm _ v]
  rw [← he]
  exact hp.translate v

/-- Atomic Minkowski existence, with the origin placed in the polytope. -/
theorem realize (hn : 2 ≤ n) (σ : Measure (U n)) [IsFiniteMeasure σ]
    (hf : σ.support.Finite) (hb : (∫ u : U n, (u : E n) ∂σ) = 0)
    (hs : ∀ v : U n, σ {u | ⟪u.val, v.val⟫ ≠ 0} ≠ 0) :
    ∃ P : ConvexBody (E n), (0 : E n) ∈ P ∧
      (interior (P : Set (E n))).Nonempty ∧ Convex.IsPolytope (P : Set (E n)) ∧
      areaMeasure (n-1) P = σ := by
  classical
  let _ := hf.fintype
  let m := Fintype.card σ.support
  let e : Fin m ≃ σ.support := (Fintype.equivFin σ.support).symm
  let u : Fin m → U n := fun i => (e i).val
  let a : Fin m → ℝ := fun i => σ.real {u i}
  have hu : Function.Injective u := Subtype.val_injective.comp e.injective
  have ha : ∀ i, 0 < a i := fun i => ENNReal.toReal_pos
    (atom_pos hf (e i).property).ne' (measure_ne_top σ _)
  have hex : ∀ v ∈ σ.support, ∃ i, u i = v := by
    intro v hv
    exact ⟨e.symm ⟨v, hv⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩
  have he : σ = Measure.sum (fun i => σ {u i} • Measure.dirac (u i)) := by
    have hu' : (⋃ i, {u i}) = σ.support := by
      ext v
      simp only [mem_iUnion, mem_singleton_iff]
      exact ⟨by rintro ⟨i, rfl⟩; exact (e i).property, fun hv =>
        (hex v hv).imp fun _ h => h.symm⟩
    have hd : Pairwise (Function.onFun Disjoint fun i => ({u i} : Set (U n))) :=
      fun i j hij => disjoint_singleton.mpr (hu.ne hij)
    have h := Measure.restrict_iUnion (μ := σ) hd (fun i => measurableSet_singleton _)
    rw [hu', Measure.restrict_eq_self_of_ae_mem
      (show ∀ᵐ x ∂σ, x ∈ σ.support from Measure.support_mem_ae)] at h
    simpa only [Measure.restrict_singleton] using h
  have hc : ∑ i, a i • (u i).val = 0 := by
    rw [he, integral_sum_dirac (fun i => measure_ne_top σ {u i}), tsum_fintype] at hb
    exact hb
  have hsp : ∀ v : E n, v ≠ 0 → ∃ i, ⟪(u i).val, v⟫ ≠ 0 := by
    intro v hv
    let w : U n := ⟨‖v‖⁻¹ • v, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by positivity),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩
    obtain ⟨z, hz, hzs⟩ := Measure.nonempty_inter_support_of_pos (pos_iff_ne_zero.mpr (hs w))
    obtain ⟨i, rfl⟩ := hex z hzs
    refine ⟨i, fun h => hz ?_⟩
    change ⟪(u i).val, ‖v‖⁻¹ • v⟫ = 0
    rw [real_inner_smul_right, h, mul_zero]
  obtain ⟨P, hi, hp, hm⟩ := exists_polytope_areaMeasure_eq hn hu ha hc hsp
  obtain ⟨p, hpi⟩ := hi
  refine ⟨(-p) +ᵥ P, ?_, ?_, translate_poly hp _, ?_⟩
  · rw [← SetLike.mem_coe, coe_vadd]
    exact ⟨p, interior_subset hpi, neg_add_cancel _⟩
  · rw [coe_vadd, interior_vadd]
    exact ⟨0, p, hpi, neg_add_cancel _⟩
  · rw [areaMeasure_vadd, hm]
    conv_rhs => rw [he, Measure.sum_fintype]
    simp only [a, Measure.real, ENNReal.ofReal_toReal (measure_ne_top σ _)]

variable {σ : ℕ → Measure (U n)} [∀ i, IsFiniteMeasure (σ i)]

private theorem int_cont {τ : Measure (U n)} [IsFiniteMeasure τ] {f : U n → ℝ}
    (hf : Continuous f) : Integrable f τ :=
  hf.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact

private theorem cosine_cont (v : U n) : Continuous (fun u : U n => |⟪u.val, v.val⟫|) :=
  (continuous_subtype_val.inner continuous_const).abs

private theorem cosine_compare (τ : Measure (U n)) [IsFiniteMeasure τ] (v w : U n) :
    (∫ u : U n, |⟪u.val, v.val⟫| ∂τ) ≤
      (∫ u : U n, |⟪u.val, w.val⟫| ∂τ) + τ.real univ * dist w v := by
  rw [← smul_eq_mul, ← integral_const, ← integral_add (int_cont (cosine_cont w))
    (integrable_const _)]
  apply integral_mono (int_cont (cosine_cont v)) ((int_cont (cosine_cont w)).add
    (integrable_const _))
  intro u
  change |⟪u.val, v.val⟫| ≤ |⟪u.val, w.val⟫| + dist w v
  rw [add_comm, ← sub_le_iff_le_add, dist_comm, Subtype.dist_eq, dist_eq_norm]
  refine (abs_sub_abs_le_abs_sub _ _).trans ?_
  rw [← inner_sub_right]
  simpa only [norm_eq_of_mem_sphere u, one_mul] using
    abs_real_inner_le_norm u.val (v.val - w.val)

/-- The cosine transforms stay uniformly positive in every direction. -/
private theorem cosine_lower (hn : 1 ≤ n) (hK : (0 : E n) ∈ interior (K : Set (E n)))
    (hw : ∀ f : U n → ℝ, Continuous f → Tendsto (fun i => ∫ u, f u ∂σ i) atTop
      (𝓝 (∫ u, f u ∂areaMeasure (n-1) K))) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, ∀ v : U n, c ≤ ∫ u : U n, |⟪u.val, v.val⟫| ∂σ i := by
  by_contra! hf
  have hbad (j : ℕ) : ∃ i, j ≤ i ∧ ∃ v : U n,
      (∫ u : U n, |⟪u.val, v.val⟫| ∂σ i) < 1 / ((j : ℝ) + 1) := by
    exact frequently_atTop.mp (hf _ (by positivity)) j
  choose φ hφ v hv using hbad
  have hφ' := tendsto_atTop_mono hφ tendsto_id
  obtain ⟨w, ψ, hψ, hwt⟩ := CompactSpace.tendsto_subseq v
  have hsub := hφ'.comp hψ.tendsto_atTop
  have hmass : Tendsto (fun i => (σ i).real univ) atTop
      (𝓝 ((areaMeasure (n-1) K).real univ)) := by
    simpa using hw (fun _ => 1) continuous_const
  have hzero := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hψ.tendsto_atTop
  have hlim := hzero.add ((hmass.comp hsub).mul (hwt.dist tendsto_const_nhds (b := w)))
  have hle := le_of_tendsto_of_tendsto'
    ((hw _ (cosine_cont w)).comp hsub) hlim (fun i =>
      (cosine_compare (σ (φ (ψ i))) w (v (ψ i))).trans
        (add_le_add_left (hv (ψ i)).le _))
  have hp : 0 < ∫ u : U n, |⟪u.val, w.val⟫| ∂areaMeasure (n-1) K := by
    apply (integral_pos_iff_support_of_nonneg (fun _ => abs_nonneg _)
      (int_cont (cosine_cont w))).mpr
    simp only [Function.support, ne_eq, abs_eq_zero]
    exact pos_iff_ne_zero.mpr
      (areaMeasure_inner_ne_zero_ne_zero_of_nonempty_interior hn ⟨0, hK⟩ w)
  exact hp.not_ge (by simpa using hle)

private theorem norm_bound (hn : 1 ≤ n) {P : ConvexBody (E n)} (h₀ : (0 : E n) ∈ P)
    {c : ℝ} (hc : 0 < c)
    (h : ∀ v : U n, c ≤ ∫ u : U n, |⟪u.val, v.val⟫| ∂areaMeasure (n-1) P)
    (x : E n) (hx : x ∈ P) :
    ‖x‖ ≤ (2 * (n : ℝ) / c) * volume.real (P : Set (E n)) := by
  have hv : 0 ≤ volume.real (P : Set (E n)) := measureReal_nonneg
  by_cases h0 : x = 0
  · rw [h0, norm_zero]; positivity
  let v : U n := ⟨‖x‖⁻¹ • x, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]⟩
  have he : ‖x‖ • v.val = x := smul_inv_smul₀ (norm_ne_zero_iff.mpr h0) x
  have hcmp (u : U n) : ‖x‖ * |⟪u.val, v.val⟫| ≤
      2 * P.innerSupportFun u.val - ⟪x, u.val⟫ := by
    rw [← abs_of_nonneg (norm_nonneg x), ← abs_mul,
      ← real_inner_smul_right, he, real_inner_comm]
    have hpos := P.inner_le_innerSupportFun u.val h₀
    rw [inner_zero_left] at hpos
    exact abs_le.mpr ⟨by linarith, by linarith [P.inner_le_innerSupportFun u.val hx]⟩
  have h₁ : Integrable (fun u : U n => ‖x‖ * |⟪u.val, v.val⟫|) (areaMeasure (n-1) P) :=
    int_cont (continuous_const.mul (cosine_cont v))
  have h₂ : Integrable (fun u : U n => 2 * P.innerSupportFun u.val) (areaMeasure (n-1) P) :=
    int_cont (continuous_const.mul (Convex.continuous_innerSupportFun_sphere P))
  have h₃ : Integrable (fun u : U n => ⟪x, u.val⟫) (areaMeasure (n-1) P) :=
    int_cont (continuous_const.inner continuous_subtype_val)
  have ha := integral_mono h₁ (h₂.sub h₃) hcmp
  simp only [Pi.sub_apply] at ha
  rw [integral_const_mul, integral_sub h₂ h₃, integral_inner_areaMeasure_eq_zero, sub_zero,
    integral_const_mul] at ha
  have hmq := mixedQuermassintegral_eq_inv_mul_integral_areaMeasure hn le_rfl P P
  rw [Nat.sub_self, mixedQuermassintegral_self, quermassintegralMixed_zero hn] at hmq
  have hm := (mul_le_mul_of_nonneg_left (h v) (norm_nonneg x)).trans ha
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  rw [hmq, mul_assoc, mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (show 0 < n from hn).ne')]
  exact hm

private theorem volume_upper (hn : 2 ≤ n) (hK : (0 : E n) ∈ interior (K : Set (E n)))
    (P : ℕ → ConvexBody (E n))
    (hw : ∀ f : U n → ℝ, Continuous f → Tendsto
      (fun i => ∫ u, f u ∂areaMeasure (n-1) (P i)) atTop
      (𝓝 (∫ u, f u ∂areaMeasure (n-1) K))) :
    ∃ V : ℝ, 0 < V ∧ ∀ᶠ i in atTop, volume.real (P i : Set (E n)) ≤ V := by
  have h1 : 1 ≤ n := by omega
  have ht : Tendsto (fun i => mixedQuermassintegral 0 (P i) K) atTop
      (𝓝 (quermassintegralMixed 0 K)) := by
    have h := (hw _ (Convex.continuous_innerSupportFun_sphere K)).const_mul (n : ℝ)⁻¹
    simpa only [← mixedQuermassintegral_eq_inv_mul_integral_areaMeasure h1 le_rfl,
      Nat.sub_self, mixedQuermassintegral_self] using h
  have hp := quermassintegralMixed_pos_of_nonempty_interior 0
    (show (interior (K : Set (E n))).Nonempty from ⟨_, hK⟩)
  let b := quermassintegralMixed 0 K
  refine ⟨max 1 ((b+1)^n / b), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  filter_upwards [ht.eventually_lt_const (show b < b + 1 by linarith)] with i hi
  rw [← quermassintegralMixed_zero h1]
  rcases le_total (quermassintegralMixed 0 (P i)) 1 with hle | hge
  · exact hle.trans (le_max_left _ _)
  apply le_max_of_le_right
  have hgm := quermassintegralMixed_genMinkowski hn le_rfl (P i) K
  rw [Nat.sub_self] at hgm
  have hpow : quermassintegralMixed 0 (P i) ≤ quermassintegralMixed 0 (P i) ^ (n-1) := by
    simpa using pow_le_pow_right₀ hge (show 1 ≤ n-1 by omega)
  exact hpow.trans ((le_div_iff₀ hp).mpr
    (hgm.trans (pow_le_pow_left₀ (mixedQuermassintegral_nonneg _ _ _) hi.le n)))

/-- The same radius bound gives a lower volume bound after division by
the volume. This prevents a lower-dimensional subsequential limit. -/
private theorem volume_lower (hn : 1 ≤ n) {P : ConvexBody (E n)}
    (hi : (interior (P : Set (E n))).Nonempty) {R : ℝ}
    (hr : ∀ x ∈ P, ‖x‖ ≤ R * volume.real (P : Set (E n))) :
    1 ≤ volume.real (P : Set (E n)) ^ (n-1) * volume.real (Metric.closedBall (0 : E n) R) := by
  have hvol := quermassintegralMixed_pos_of_nonempty_interior 0 hi
  rw [quermassintegralMixed_zero hn] at hvol
  let v := volume.real (P : Set (E n))
  let B := Metric.closedBall (0 : E n) R
  have hs : (P : Set (E n)) ⊆ v • B := by
    intro x hx
    refine ⟨v⁻¹ • x, ?_, smul_inv_smul₀ hvol.ne' x⟩
    rw [show B = _ from rfl, Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr hvol).le, inv_mul_le_iff₀ hvol, mul_comm]
    exact hr x hx
  have h := measureReal_mono (μ := volume) hs
    ((isCompact_closedBall (0 : E n) R).smul v).measure_lt_top.ne
  have he : volume.real (v • B) = v^n * volume.real B := by
    rw [Measure.real, Measure.addHaar_smul_of_nonneg volume hvol.le,
      finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_pos hvol _).le]
    rfl
  apply le_of_mul_le_mul_left _ hvol
  simpa only [mul_one, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hn, v, B] using
    h.trans_eq he

private theorem translate_dist (x : E n) (P Q : ConvexBody (E n)) :
    dist (x +ᵥ P) (x +ᵥ Q) = dist P Q := by
  have he (X : ConvexBody (E n)) : x +ᵥ X = ConvexBody.singleton x + X := by
    apply SetLike.coe_injective
    rw [coe_vadd, coe_add, coe_singleton, singleton_add]
    rfl
  rw [he, he, dist_singleton_add]

/-- Inverting the area measure is continuous modulo translations at any
full-dimensional body. The input sequence need not consist of polytopes. -/
theorem exists_translate (hn : 2 ≤ n) (hK : (0 : E n) ∈ interior (K : Set (E n)))
    (P : ℕ → ConvexBody (E n)) (hP : ∀ i, (0 : E n) ∈ P i)
    (hi : ∀ i, (interior (P i : Set (E n))).Nonempty)
    (hw : ∀ f : U n → ℝ, Continuous f → Tendsto
      (fun i => ∫ u, f u ∂areaMeasure (n-1) (P i)) atTop
      (𝓝 (∫ u, f u ∂areaMeasure (n-1) K))) :
    ∃ x : ℕ → E n, Tendsto (fun i => x i +ᵥ P i) atTop (𝓝 K) := by
  have h1 : 1 ≤ n := by omega
  obtain ⟨V, hV, hv⟩ := volume_upper hn hK P hw
  obtain ⟨c, hc, hcl⟩ := cosine_lower (σ := fun i => areaMeasure (n-1) (P i)) h1 hK hw
  let R := 2 * (n : ℝ) / c
  have hr : 0 < R := by unfold R; positivity
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hv.and hcl)
  have hnorm (i : ℕ) (h : N ≤ i) (x : E n) (hx : x ∈ P i) :
      ‖x‖ ≤ R * volume.real (P i : Set (E n)) :=
    norm_bound h1 (hP i) hc (hN i h).2 x hx
  let T := fun i => range (fun x : E n => x +ᵥ P i)
  have hd : Tendsto (fun i => infDist K (T i)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    simp only [Real.dist_eq, sub_zero, abs_of_nonneg infDist_nonneg]
    by_contra hbad
    have he (j : ℕ) : ∃ i, max j N ≤ i ∧ ¬ infDist K (T i) < ε :=
      frequently_atTop.mp (not_eventually.mp hbad) _
    choose φ hφ hf using he
    have hφ' : Tendsto φ atTop atTop :=
      tendsto_atTop_mono (fun j => (le_max_left _ _).trans (hφ j)) tendsto_id
    have hφN (j : ℕ) : N ≤ φ j := (le_max_right _ _).trans (hφ j)
    obtain ⟨L, ψ, hψ, hL⟩ := blaschke_selection (K := P ∘ φ) (mul_pos hr hV).le
      (fun j x hx => (hnorm _ (hφN j) x hx).trans
        (mul_le_mul_of_nonneg_left (hN _ (hφN j)).1 hr.le))
    have hsub := hφ'.comp hψ.tendsto_atTop
    have hfull : (interior (L : Set (E n))).Nonempty := by
      let b := volume.real (Metric.closedBall (0 : E n) R)
      have ht := (Convex.continuous_volumeReal_convexBody.continuousAt.tendsto.comp hL)
      have hh : 1 ≤ volume.real (L : Set (E n)) ^ (n-1) * b :=
        ge_of_tendsto ((ht.pow (n-1)).mul_const b) (Eventually.of_forall fun i =>
          volume_lower h1 (hi _) (hnorm _ (hφN (ψ i))))
      have hl : 0 < volume.real (L : Set (E n)) := by
        apply lt_of_le_of_ne measureReal_nonneg
        intro heq
        rw [← heq, zero_pow (by omega : n-1 ≠ 0), zero_mul] at hh
        exact one_pos.not_ge hh
      exact (L.convex.addHaar_pos_iff_interior_nonempty
        (μ := volume)).mp (ENNReal.toReal_pos_iff.mp hl).1
    have heq : areaMeasure (n-1) L = areaMeasure (n-1) K := by
      apply measure_eq_of_integral_innerSupportFun_eq
      intro Y
      let g : C(U n, ℝ) := ⟨fun u => Y.innerSupportFun u.val,
        Convex.continuous_innerSupportFun_sphere Y⟩
      exact tendsto_nhds_unique
        ((continuous_integral_areaMeasure (n-1) g).continuousAt.tendsto.comp hL)
        ((hw g g.continuous).comp hsub)
    obtain ⟨x, rfl⟩ := exists_vadd_eq_of_areaMeasure_eq hn hfull ⟨0, hK⟩ heq
    obtain ⟨j, hj⟩ := (Metric.tendsto_nhds.mp hL ε hε).exists
    apply hf (ψ j)
    refine lt_of_le_of_lt (infDist_le_dist_of_mem
      (show x +ᵥ P (φ (ψ j)) ∈ T (φ (ψ j)) from mem_range_self x)) ?_
    rwa [translate_dist, dist_comm]
  have he (i : ℕ) : ∃ x : E n, dist (x +ᵥ P i) K <
      infDist K (T i) + 1 / ((i : ℝ) + 1) := by
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := (infDist_lt_iff (show (T i).Nonempty from range_nonempty _)).mp
      (lt_add_of_pos_right (infDist K (T i)) (by positivity : (0 : ℝ) < 1 / ((i : ℝ) + 1)))
    exact ⟨x, (dist_comm _ _).trans_lt hx⟩
  choose x hx using he
  refine ⟨x, Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  have hu := hd.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [add_zero] at hu
  filter_upwards [hu.eventually_lt_const hε] with i hi'
  exact (hx i).trans hi'

end AreaApprox

/-- Discrete approximation with the prescribed surface area measure at
each index, with translations chosen for convergence of the full sequence. -/
theorem areaApprox (hn : 2 ≤ n) (hK : (0 : E n) ∈ interior (K : Set (E n)))
    (σ : ℕ → Measure (U n)) [∀ i, IsFiniteMeasure (σ i)]
    (hfin : ∀ i, (σ i).support.Finite)
    (hbal : ∀ i, (∫ u : U n, (u : E n) ∂σ i) = 0)
    (hspan : ∀ i (v : U n), σ i {u | ⟪u.val, v.val⟫ ≠ 0} ≠ 0)
    (hw : ∀ f : U n → ℝ, Continuous f → Tendsto (fun i => ∫ u, f u ∂σ i) atTop
      (𝓝 (∫ u, f u ∂areaMeasure (n-1) K))) :
    ∃ P : ℕ → ConvexBody (E n), Tendsto P atTop (𝓝 K) ∧
      ∀ i, (interior (P i : Set (E n))).Nonempty ∧ Convex.IsPolytope (P i : Set (E n)) ∧
        areaMeasure (n-1) (P i) = σ i := by
  choose P h₀ hi hp he using fun i =>
    AreaApprox.realize hn (σ i) (hfin i) (hbal i) (hspan i)
  obtain ⟨x, hx⟩ := AreaApprox.exists_translate hn hK P h₀ hi (by simpa only [he] using hw)
  refine ⟨_, hx, fun i => ⟨?_, AreaApprox.translate_poly (hp i) _, ?_⟩⟩
  · rw [coe_vadd, interior_vadd]
    exact (hi i).vadd_set
  · rw [areaMeasure_vadd, he]

end Dar
