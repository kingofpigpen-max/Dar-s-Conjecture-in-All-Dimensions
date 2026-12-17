module

public import Dar.ContactPosition
public import PaperLib.Geometry.Convex.LpMinkowski.SurfaceArea
public import TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-!
# Contact measures from continuous Wulff variations

Write g = min(hK, hL) and q(u) = z ⋅ u. The continuous functions

  fⱼ = min(j (hK - g), j (hL - g) + q)

give inner Wulff perturbations of the intersection for 0 < t ≤ 1/j.
As j tends to infinity they converge to the directional integrand on
the strict and common parts of the surface area measure. The reverse
estimate follows by interpolating between the initial and translated
intersections, then taking the first variation of a containing Wulff shape.

We derive the right derivative of the overlap and a balanced splitting
of the ordinary surface area measure, independent of the choice of origin.
-/

open MeasureTheory Set Filter
open scoped Topology Pointwise RealInnerProductSpace

namespace Dar

local notation "𝔼" n:arg => EuclideanSpace ℝ (Fin n)

namespace Wulff

private noncomputable def approx (j : ℕ) (a b q : ℝ) : ℝ :=
  min (j * (a - min a b)) (j * (b - min a b) + q)

private theorem bound (j : ℕ) (a b q : ℝ) : ‖approx j a b q‖ ≤ |q| := by
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · exact le_min
      ((neg_nonpos.mpr (abs_nonneg q)).trans
        (mul_nonneg hj (sub_nonneg.mpr (min_le_left a b))))
      ((neg_abs_le q).trans
        (le_add_of_nonneg_left (mul_nonneg hj (sub_nonneg.mpr (min_le_right a b)))))
  · unfold approx
    rcases le_total a b with h | h
    · rw [min_eq_left h, sub_self, mul_zero]
      exact (min_le_left _ _).trans (abs_nonneg _)
    · rw [min_eq_right h, sub_self, mul_zero, zero_add]
      exact (min_le_right _ _).trans (le_abs_self q)

private theorem limit (a b q : ℝ) : Tendsto (fun j => approx j a b q) atTop
    (𝓝 ((if b < a then q else 0) + if b = a then min 0 q else 0)) := by
  apply tendsto_const_nhds.congr'
  rcases lt_trichotomy b a with h | h | h
  · obtain ⟨N, hN⟩ := exists_nat_gt (q / (a - b))
    filter_upwards [eventually_ge_atTop N] with j hj
    have hj' : q ≤ (j : ℝ) * (a - b) :=
      (div_le_iff₀ (sub_pos.mpr h)).mp (hN.le.trans (Nat.cast_le.mpr hj))
    simp [approx, h, h.ne, min_eq_right h.le, min_eq_right hj']
  · subst b
    exact Eventually.of_forall fun j => by simp [approx]
  · obtain ⟨N, hN⟩ := exists_nat_gt (-q / (b - a))
    filter_upwards [eventually_ge_atTop N] with j hj
    have hj' : -q ≤ (j : ℝ) * (b - a) :=
      (div_le_iff₀ (sub_pos.mpr h)).mp (hN.le.trans (Nat.cast_le.mpr hj))
    have hpos : 0 ≤ (j : ℝ) * (b - a) + q := by linarith
    simp [approx, not_lt.mpr h.le, h.ne', min_eq_left h.le, min_eq_left hpos]

private theorem feasible {a b c q t : ℝ} {j : ℕ} (hc : c ≤ min a b)
    (ht : 0 ≤ t) (hj : t * j ≤ 1) :
    c + t * approx j a b q ≤ a ∧ c + t * approx j a b q ≤ b + t * q := by
  constructor
  · have hx : t * approx j a b q ≤ a - min a b := by
      calc
        _ ≤ t * (j * (a - min a b)) := mul_le_mul_of_nonneg_left (min_le_left _ _) ht
        _ = t * j * (a - min a b) := (mul_assoc ..).symm
        _ ≤ _ := mul_le_of_le_one_left (sub_nonneg.mpr (min_le_left _ _)) hj
    linarith only [hx, hc]
  · have hx : t * approx j a b q ≤ b - min a b + t * q := by
      calc
        _ ≤ t * (j * (b - min a b) + q) := mul_le_mul_of_nonneg_left (min_le_right _ _) ht
        _ = t * j * (b - min a b) + t * q := by ring
        _ ≤ _ := add_le_add
          (mul_le_of_le_one_left (sub_nonneg.mpr (min_le_right _ _)) hj) le_rfl
    linarith only [hx, hc]

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

private theorem limit_integral (S : Measure X) [IsFiniteMeasure S]
    {a b q : X → ℝ} (ha : Continuous a) (hb : Continuous b) (hq : Continuous q) :
    Tendsto (fun j => ∫ x, approx j (a x) (b x) (q x) ∂S) atTop
      (𝓝 ((∫ x in {x | b x < a x}, q x ∂S) +
        ∫ x in {x | b x = a x}, min 0 (q x) ∂S)) := by
  classical
  let B := {x | b x < a x}
  let T := {x | b x = a x}
  have hB : MeasurableSet B := measurableSet_lt hb.measurable ha.measurable
  have hT : MeasurableSet T := (isClosed_eq hb ha).measurableSet
  have hi : Integrable q S := hq.integrable_of_hasCompactSupport (isClosed_tsupport q).isCompact
  have hi' : Integrable (fun x => min 0 (q x)) S :=
    (continuous_const.min hq).integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  have hc (j : ℕ) : Continuous (fun x => approx j (a x) (b x) (q x)) :=
    (continuous_const.mul (ha.sub (ha.min hb))).min
      ((continuous_const.mul (hb.sub (ha.min hb))).add hq)
  rw [← integral_indicator hB, ← integral_indicator hT,
    ← integral_add (hi.indicator hB) (hi'.indicator hT)]
  apply tendsto_integral_of_dominated_convergence (fun x => |q x|)
    (fun j => (hc j).aestronglyMeasurable) hi.abs
  · exact fun j => Eventually.of_forall fun x => bound j _ _ _
  · apply Eventually.of_forall
    intro x
    simpa only [B, T, Set.indicator, mem_ofPred_eq] using limit (a x) (b x) (q x)

/-! ## Inner perturbations and active normals -/

private noncomputable abbrev U (n : ℕ) := Metric.sphere (0 : 𝔼 n) 1

variable {n : ℕ}

private noncomputable def coord : 𝔼 n ≃L[ℝ] Space n :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)

private noncomputable def normal (u : U n) : Space n := coord u.1

private theorem normal_cont : Continuous (normal (n := n)) :=
  coord.continuous.comp continuous_subtype_val

private theorem moment (μ : Measure (U n)) :
    (∫ u, normal u ∂μ) = 0 ↔ (∫ u, u.1 ∂μ) = 0 := by
  unfold normal
  rw [coord.integral_comp_comm (fun u : U n => u.1), map_eq_zero_iff _ coord.injective]

private noncomputable def dir (z : 𝔼 n) (u : U n) : ℝ := ⟪z, u.1⟫

private theorem dir_cont (z : 𝔼 n) : Continuous (dir z) :=
  continuous_const.inner continuous_subtype_val

private theorem dir_eq (z : 𝔼 n) (u : U n) :
    dir z u = ∑ i, coord z i * normal u i := by
  simp only [dir, PiLp.inner_apply, Real.inner_apply]
  rfl

private noncomputable def sf (K : ConvexBody (𝔼 n)) (u : U n) : ℝ := K.innerSupportFun u.1

private theorem sf_cont (K : ConvexBody (𝔼 n)) : Continuous (sf K) :=
  Convex.continuous_innerSupportFun_sphere K

private noncomputable def test (C : ConvexBody (𝔼 n)) (f : U n → ℝ) (t : ℝ) :=
  Convex.wulffShape (fun u => sf C u + t * f u)

private theorem test_zero (C : ConvexBody (𝔼 n)) (f : U n → ℝ) :
    test C f 0 = (C : Set (𝔼 n)) := by
  simp [test, sf, Convex.wulffShape_innerSupportFun_eq]

private theorem subset_body (K : ConvexBody (𝔼 n)) {x : 𝔼 n}
    (h : ∀ u : U n, ⟪x, u.1⟫ ≤ sf K u) : x ∈ (K : Set (𝔼 n)) := by
  rw [← Convex.wulffShape_innerSupportFun_eq K]
  exact h

attribute [local instance] Convex.isFiniteMeasure_lpSurfaceAreaMeasure

variable (K L C : ConvexBody (𝔼 n))
  (hC : (C : Set (𝔼 n)) = (K : Set (𝔼 n)) ∩ (L : Set (𝔼 n)))
  (h₀ : 0 ∈ interior (C : Set (𝔼 n)))

include hC in
private theorem sf_le (u : U n) : sf C u ≤ min (sf K u) (sf L u) := by
  apply ConvexBody.innerSupportFun_le_iff.mpr
  intro x hx
  have hx' : x ∈ (K : Set (𝔼 n)) ∩ (L : Set (𝔼 n)) := hC ▸ (show x ∈ (C : Set (𝔼 n)) from hx)
  exact le_min (ConvexBody.inner_le_innerSupportFun _ hx'.1)
    (ConvexBody.inner_le_innerSupportFun _ hx'.2)

include h₀ in
private theorem positive : 0 < volume.real (C : Set (𝔼 n)) := by
  have hm := isOpen_interior.measure_pos volume (show (interior (C : Set (𝔼 n))).Nonempty
    from ⟨0, h₀⟩)
  exact ENNReal.toReal_pos (hm.trans_le (measure_mono interior_subset)).ne'
    C.isCompact.measure_lt_top.ne

-- Increasing hC towards min(hK,hL) leaves the Wulff shape unchanged.
-- The variation of volume in this direction is therefore zero.
include hC h₀ in
private theorem active :
    ∀ᵐ u ∂Convex.lpSurfaceAreaMeasure 1 C, sf C u = min (sf K u) (sf L u) := by
  let f := fun u => min (sf K u) (sf L u) - sf C u
  have hf : Continuous f := ((sf_cont K).min (sf_cont L)).sub (sf_cont C)
  have hf₀ : 0 ≤ f := fun u => sub_nonneg.mpr (sf_le K L C hC u)
  have hfint : Integrable f (Convex.lpSurfaceAreaMeasure 1 C) :=
    hf.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  have hle (t : ℝ) (ht : t ≤ 1) : test C f t ⊆ (C : Set (𝔼 n)) := by
    intro x hx
    have aux (u : U n) : ⟪x, u.1⟫ ≤ min (sf K u) (sf L u) := by
      calc
        _ ≤ sf C u + t * f u := hx u
        _ ≤ sf C u + f u := by gcongr; exact mul_le_of_le_one_left (hf₀ u) ht
        _ = _ := add_sub_cancel _ _
    rw [hC]
    exact ⟨subset_body K fun u => (aux u).trans (min_le_left _ _),
      subset_body L fun u => (aux u).trans (min_le_right _ _)⟩
  have hd : HasDerivWithinAt (fun t => volume.real (test C f t))
      (∫ u, f u ∂Convex.lpSurfaceAreaMeasure 1 C) (Ioi 0) 0 :=
    (Convex.hasDerivAt_volumeReal_wulffShape C h₀ hf).hasDerivWithinAt
  have hz : (∫ u, f u ∂Convex.lpSurfaceAreaMeasure 1 C) ≤ 0 := by
    apply le_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope'
      (show (0 : ℝ) ∉ Ioi 0 from lt_irrefl 0)).mp hd)
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
    rw [slope_def_field, sub_zero, test_zero]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
      (measureReal_mono (hle t ht.2) C.isCompact.measure_lt_top.ne)) ht.1.le
  have he := (integral_eq_zero_iff_of_nonneg hf₀ hfint).mp
    (le_antisymm hz (integral_nonneg hf₀))
  filter_upwards [he] with u hu
  exact (sub_eq_zero.mp hu).symm

private noncomputable def cut (z : 𝔼 n) (t : ℝ) :=
  (K : Set (𝔼 n)) ∩ shift (t • z) (L : Set (𝔼 n))

private theorem cut_compact (z : 𝔼 n) (t : ℝ) : IsCompact (cut K L z t) :=
  K.isCompact.inter (L.isCompact.image (continuous_const.add continuous_id))

include hC in
private theorem cut_zero (z : 𝔼 n) : cut K L z 0 = (C : Set (𝔼 n)) := by
  simp [cut, shift, hC]

private noncomputable def innerTest (z : 𝔼 n) (j : ℕ) (u : U n) :=
  approx j (sf K u) (sf L u) (dir z u)

private theorem innerTest_cont (z : 𝔼 n) (j : ℕ) : Continuous (innerTest K L z j) :=
  (continuous_const.mul ((sf_cont K).sub ((sf_cont K).min (sf_cont L)))).min
    ((continuous_const.mul ((sf_cont L).sub ((sf_cont K).min (sf_cont L)))).add (dir_cont z))

private noncomputable def D (z : 𝔼 n) :=
  contactSlope (Convex.lpSurfaceAreaMeasure 1 C) normal (sf K) (sf L) (coord z)

private theorem innerTest_limit (z : 𝔼 n) :
    Tendsto (fun j => ∫ u, innerTest K L z j u ∂Convex.lpSurfaceAreaMeasure 1 C)
      atTop (𝓝 (D K L C z)) := by
  have h := limit_integral (Convex.lpSurfaceAreaMeasure 1 C) (sf_cont K) (sf_cont L) (dir_cont z)
  unfold D contactSlope
  simp only [dir_eq] at h
  unfold innerTest
  simp only [dir_eq]
  exact h

include hC in
private theorem innerTest_le (z : 𝔼 n) {j : ℕ} {t : ℝ} (ht : 0 ≤ t) (hj : t * j ≤ 1) :
    test C (innerTest K L z j) t ⊆ cut K L z t := by
  intro x hx
  have hu (u : U n) : ⟪x, u.1⟫ ≤ sf K u ∧ ⟪x, u.1⟫ ≤ sf L u + t * dir z u := by
    obtain ⟨h₁, h₂⟩ := feasible (q := dir z u) (sf_le K L C hC u) ht hj
    exact ⟨(hx u).trans h₁, (hx u).trans h₂⟩
  refine ⟨subset_body K (fun u => (hu u).1), x - t • z, subset_body L ?_, add_sub_cancel _ _⟩
  intro u
  rw [inner_sub_left, real_inner_smul_left]
  exact sub_le_iff_le_add.mpr (hu u).2

/-! ## Upper bounds by interpolation -/

-- A supporting hyperplane for the nth root of Wulff volume gives a
-- global estimate on any compact set bounded by the test function.
private noncomputable def weight :=
  (n : ℝ)⁻¹ * volume.real (C : Set (𝔼 n)) ^ ((n : ℝ)⁻¹ - 1)

include h₀ in
private theorem weight_pos (hn : 0 < n) : 0 < weight C :=
  mul_pos (by positivity) (Real.rpow_pos_of_pos (positive C h₀) _)

include h₀ in
private theorem root_test {f : U n → ℝ} (hf : Continuous f) :
    HasDerivWithinAt (fun t => volume.real (test C f t) ^ (n : ℝ)⁻¹)
      ((∫ u, f u ∂Convex.lpSurfaceAreaMeasure 1 C) * weight C) (Ioi 0) 0 := by
  have hd : HasDerivAt (fun t => volume.real (test C f t))
      (∫ u, f u ∂Convex.lpSurfaceAreaMeasure 1 C) 0 :=
    Convex.hasDerivAt_volumeReal_wulffShape C h₀ hf
  have hnz : volume.real (test C f 0) ≠ 0 := by
    rw [test_zero]
    exact (positive C h₀).ne'
  simpa only [weight, test_zero, mul_assoc] using
    (hd.rpow_const (p := (n : ℝ)⁻¹) (Or.inl hnz)).hasDerivWithinAt (s := Ioi 0)

include h₀ in
private theorem root_upper (hn : 0 < n) {f : U n → ℝ} (hf : Continuous f)
    {B : Set (𝔼 n)} (hB : IsCompact B) (hne : B.Nonempty)
    (h : ∀ y ∈ B, ∀ u : U n, ⟪y, u.1⟫ ≤ sf C u + f u) :
    volume.real B ^ (n : ℝ)⁻¹ - volume.real (C : Set (𝔼 n)) ^ (n : ℝ)⁻¹ ≤
      (∫ u, f u ∂Convex.lpSurfaceAreaMeasure 1 C) * weight C := by
  apply ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope'
    (show (0 : ℝ) ∉ Ioi 0 from lt_irrefl 0)).mp (root_test C h₀ hf))
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
  have ht' := sub_nonneg.mpr ht.2
  have hsub : (1 - t) • (C : Set (𝔼 n)) + t • B ⊆ test C f t := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    intro u
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    calc
      _ ≤ (1 - t) * sf C u + t * (sf C u + f u) :=
        add_le_add (mul_le_mul_of_nonneg_left (ConvexBody.inner_le_innerSupportFun _ hx) ht')
          (mul_le_mul_of_nonneg_left (h y hy u) ht.1.le)
      _ = _ := by ring
  have htest : IsCompact (test C f t) :=
    Convex.isCompact_wulffShape ((sf_cont C).add (continuous_const.mul hf))
  have hfin := ((C.isCompact.smul (1 - t)).add (hB.smul t)).measure_lt_top (μ := volume)
  have hdim : Module.finrank ℝ (𝔼 n) ≠ 0 := by rw [finrank_euclideanSpace_fin]; exact hn.ne'
  have hbm := TauCeti.mul_volume_real_rpow_add_mul_volume_real_rpow_le hdim
    C.nonempty hne hB.measurableSet.nullMeasurableSet ht' ht.1.le hfin.ne
  rw [finrank_euclideanSpace_fin] at hbm
  have hr := hbm.trans (Real.rpow_le_rpow measureReal_nonneg
    (measureReal_mono hsub htest.measure_lt_top.ne) (by positivity))
  rw [slope_def_field, sub_zero, test_zero, le_div_iff₀ ht.1]
  linarith only [hr]

-- For fixed t the secant on the active normals lies below every
-- approximation with j ≥ 1/t.
private theorem outer_le {a b q t : ℝ} {j : ℕ} (ht : 0 ≤ t) (hj : 1 ≤ t * j) :
    min a (b + t * q) - min a b ≤ t * approx j a b q := by
  rw [approx, mul_min_of_nonneg _ _ ht]
  apply le_min
  · rw [← mul_assoc]
    exact (sub_le_sub (min_le_left _ _) le_rfl).trans
      (le_mul_of_one_le_left (sub_nonneg.mpr (min_le_left _ _)) hj)
  · rw [mul_add, ← mul_assoc]
    calc
      _ ≤ b + t * q - min a b := sub_le_sub (min_le_right _ _) le_rfl
      _ = b - min a b + t * q := by ring
      _ ≤ _ := add_le_add (le_mul_of_one_le_left (sub_nonneg.mpr (min_le_right _ _)) hj) le_rfl

include hC h₀ in
private theorem cut_upper (hn : 0 < n) (z : 𝔼 n) {t : ℝ} (ht : 0 < t)
    (hne : (cut K L z t).Nonempty) :
    volume.real (cut K L z t) ^ (n : ℝ)⁻¹ - volume.real (C : Set (𝔼 n)) ^ (n : ℝ)⁻¹ ≤
      t * D K L C z * weight C := by
  let f := fun u => min (sf K u) (sf L u + t * dir z u) - sf C u
  have hf : Continuous f :=
    ((sf_cont K).min ((sf_cont L).add (continuous_const.mul (dir_cont z)))).sub (sf_cont C)
  have hs : ∀ y ∈ cut K L z t, ∀ u : U n, ⟪y, u.1⟫ ≤ sf C u + f u := by
    rintro y ⟨hy, x, hx, rfl⟩ u
    dsimp only [f]
    rw [add_sub_cancel]
    refine le_min (ConvexBody.inner_le_innerSupportFun _ hy) ?_
    rw [inner_add_left, real_inner_smul_left, add_comm]
    exact add_le_add (ConvexBody.inner_le_innerSupportFun _ hx) le_rfl
  refine (root_upper C h₀ hn hf (cut_compact K L z t) hne hs).trans
    (mul_le_mul_of_nonneg_right ?_ (weight_pos C h₀ hn).le)
  apply ge_of_tendsto ((innerTest_limit K L C z).const_mul t)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / t)
  filter_upwards [eventually_ge_atTop N] with j hj
  have hj' := (div_le_iff₀ ht).mp (hN.le.trans (Nat.cast_le.mpr hj))
  rw [mul_comm] at hj'
  rw [← integral_const_mul]
  have hcont := (continuous_const (y := t)).mul (innerTest_cont K L z j)
  apply integral_mono_ae
    (hf.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact)
    (hcont.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact)
  filter_upwards [active K L C hC h₀] with u hu
  dsimp only [f, innerTest]
  rw [hu]
  exact outer_le ht.le hj'

/-! ## The right derivative -/

include hC h₀ in
private theorem cut_nonempty (z : 𝔼 n) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), (cut K L z t).Nonempty := by
  let f := innerTest K L z 0
  have hd : HasDerivAt (fun t => volume.real (test C f t))
      (∫ u, f u ∂Convex.lpSurfaceAreaMeasure 1 C) 0 :=
    Convex.hasDerivAt_volumeReal_wulffShape C h₀ (innerTest_cont K L z 0)
  have he := hd.continuousAt.eventually_ne (show volume.real (test C f 0) ≠ 0 by
    rw [test_zero]; exact (positive C h₀).ne')
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds he,
    eventually_mem_nhdsWithin] with t h ht
  exact (nonempty_of_measureReal_ne_zero h).mono
    (innerTest_le K L C hC z (j := 0) (le_of_lt ht) (by simp))

include hC h₀ in
private theorem root_derivative (hn : 0 < n) (z : 𝔼 n) :
    HasDerivWithinAt (fun t => volume.real (cut K L z t) ^ (n : ℝ)⁻¹)
      (D K L C z * weight C) (Ioi 0) 0 := by
  have hz : (0 : ℝ) ∉ Ioi 0 := lt_irrefl 0
  apply (hasDerivWithinAt_iff_tendsto_slope' hz).mpr
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro r hr
    have hlim := (innerTest_limit K L C z).mul_const (weight C)
    obtain ⟨j, hj, hrj⟩ := ((eventually_gt_atTop (0 : ℕ)).and
      ((tendsto_order.mp hlim).1 r hr)).exists
    have hd := (hasDerivWithinAt_iff_tendsto_slope' hz).mp
      (root_test C h₀ (innerTest_cont K L z j))
    have hj' : 0 < (j : ℝ) := by positivity
    filter_upwards [(tendsto_order.mp hd).1 r hrj,
      Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / j by positivity)] with t h ht
    apply h.trans_le
    rw [slope_def_field, slope_def_field, test_zero, cut_zero K L C hC, sub_zero]
    exact div_le_div_of_nonneg_right (sub_le_sub (Real.rpow_le_rpow measureReal_nonneg
      (measureReal_mono (innerTest_le K L C hC z ht.1.le ((le_div_iff₀ hj').mp ht.2))
        (cut_compact K L z t).measure_lt_top.ne) (by positivity)) le_rfl) ht.1.le
  · intro r hr
    filter_upwards [cut_nonempty K L C hC h₀ z, eventually_mem_nhdsWithin] with t hne ht
    apply lt_of_le_of_lt _ hr
    rw [slope_def_field, cut_zero K L C hC, sub_zero, div_le_iff₀ (show 0 < t from ht)]
    exact (cut_upper K L C hC h₀ hn z ht hne).trans_eq (by ring)

include h₀ in
private theorem weight_cancel (hn : 0 < n) (d : ℝ) :
    n * (volume.real (C : Set (𝔼 n)) ^ (n : ℝ)⁻¹) ^ (n - 1) * (d * weight C) = d := by
  let x := volume.real (C : Set (𝔼 n))
  have hx : 0 < x := positive C h₀
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have he : (x ^ (n : ℝ)⁻¹) ^ (n - 1) * x ^ ((n : ℝ)⁻¹ - 1) = 1 := by
    rw [← Real.rpow_mul_natCast hx.le, ← Real.rpow_add hx, Nat.cast_sub hn, Nat.cast_one]
    rw [show (n : ℝ)⁻¹ * (n - 1 : ℝ) + ((n : ℝ)⁻¹ - 1) = 0 by
      field_simp; ring, Real.rpow_zero]
  calc
    _ = d * (n * (n : ℝ)⁻¹) * ((x ^ (n : ℝ)⁻¹) ^ (n - 1) * x ^ ((n : ℝ)⁻¹ - 1)) := by
      unfold weight x
      ring
    _ = _ := by rw [he, mul_inv_cancel₀ hn', mul_one, mul_one]

include hC h₀ in
private theorem derivative (hn : 0 < n) (z : 𝔼 n) :
    HasDerivWithinAt (fun t => volume.real (cut K L z t)) (D K L C z) (Ioi 0) 0 := by
  have hd := (root_derivative K L C hC h₀ hn z).pow n
  rw [cut_zero K L C hC, weight_cancel C h₀ hn] at hd
  have he (t : ℝ) : volume.real (cut K L z t) =
      (volume.real (cut K L z t) ^ (n : ℝ)⁻¹) ^ n :=
    (Real.rpow_inv_natCast_pow measureReal_nonneg hn.ne').symm
  exact hd.congr (fun t _ => he t) (he 0)

include hC h₀ in
private theorem maximum_iff (hn : 0 < n) :
    (∀ z : 𝔼 n, volume.real ((K : Set (𝔼 n)) ∩ shift z (L : Set (𝔼 n))) ≤
      volume.real (C : Set (𝔼 n))) ↔
      BalancedContacts (Convex.lpSurfaceAreaMeasure 1 C) normal (sf C) (sf K) (sf L) := by
  have hm := (moment (Convex.lpSurfaceAreaMeasure 1 C)).mpr
    (Convex.integral_coe_lpSurfaceAreaMeasure_one_eq_zero C)
  rw [balanced_contacts_iff _ normal_cont (sf_cont K) (sf_cont L) (active K L C hC h₀) hm]
  constructor
  · intro h w
    obtain ⟨z, rfl⟩ := coord.surjective w
    apply le_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope'
      (show (0 : ℝ) ∉ Ioi 0 from lt_irrefl 0)).mp (derivative K L C hC h₀ hn z))
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    rw [slope_def_field, cut_zero K L C hC, sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h (t • z))) (le_of_lt ht)
  · intro h z
    have h₁ : cut K L z 1 = (K : Set (𝔼 n)) ∩ shift z (L : Set (𝔼 n)) := by
      rw [cut, one_smul]
    rw [← h₁]
    rcases (cut K L z 1).eq_empty_or_nonempty with he | hne
    · rw [he, measureReal_empty]
      exact measureReal_nonneg
    have hle := cut_upper K L C hC h₀ hn z zero_lt_one hne
    rw [one_mul] at hle
    have hd : D K L C z ≤ 0 := h (coord z)
    apply (Real.rpow_le_rpow_iff measureReal_nonneg measureReal_nonneg
      (show 0 < (n : ℝ)⁻¹ by positivity)).mp
    exact sub_nonpos.mp (hle.trans
      (mul_nonpos_of_nonpos_of_nonneg hd (weight_pos C h₀ hn).le))

end Wulff

open Wulff

variable {n : ℕ} (hn : 0 < n) (K L C : ConvexBody (𝔼 n))
  (hC : (C : Set (𝔼 n)) = (K : Set (𝔼 n)) ∩ (L : Set (𝔼 n)))

section Centered

variable (h₀ : 0 ∈ interior (C : Set (𝔼 n)))

include hn hC h₀

private theorem centered_derivative (z : 𝔼 n) :
    HasDerivWithinAt
      (fun t : ℝ => volume.real ((K : Set (𝔼 n)) ∩ shift (t • z) (L : Set (𝔼 n))))
      ((∫ u in {u | L.innerSupportFun u.1 < K.innerSupportFun u.1},
          ⟪z, u.1⟫ ∂ConvexBody.areaMeasure (n - 1) C) +
       ∫ u in {u | L.innerSupportFun u.1 = K.innerSupportFun u.1},
          min 0 ⟪z, u.1⟫ ∂ConvexBody.areaMeasure (n - 1) C) (Ioi 0) 0 := by
  rw [← Convex.lpSurfaceAreaMeasure_one_eq_areaMeasure hn C h₀]
  have he (u : U n) : ⟪z, u.1⟫ = ∑ i, coord z i * normal u i := dir_eq z u
  simp only [he]
  exact derivative K L C hC h₀ hn z

private theorem centered_iff :
    (∀ z : 𝔼 n,
      volume.real ((K : Set (𝔼 n)) ∩ shift z (L : Set (𝔼 n))) ≤ volume.real (C : Set (𝔼 n))) ↔
    ∃ μ ν : Measure (Metric.sphere (0 : 𝔼 n) 1),
      ConvexBody.areaMeasure (n - 1) C = μ + ν ∧
      (∫ u, u.1 ∂μ) = 0 ∧ (∫ u, u.1 ∂ν) = 0 ∧
      EqOn (fun u => C.innerSupportFun u.1) (fun u => K.innerSupportFun u.1) μ.support ∧
      EqOn (fun u => C.innerSupportFun u.1) (fun u => L.innerSupportFun u.1) ν.support := by
  have := Convex.isFiniteMeasure_lpSurfaceAreaMeasure 1 C
  rw [← Convex.lpSurfaceAreaMeasure_one_eq_areaMeasure hn C h₀, maximum_iff K L C hC h₀ hn,
    balanced_contacts_iff_support _ _ (sf_cont C) (sf_cont K) (sf_cont L)]
  refine exists_congr fun μ => exists_congr fun ν => ?_
  rw [moment μ, moment ν]
  rfl

/-- The centered contact criterion in the form used for Wulff competitors.
The two contact identities hold almost everywhere for the respective measures. -/
theorem maximum_iff_balanced_lp :
    (∀ z : 𝔼 n, volume.real ((K : Set (𝔼 n)) ∩ shift z (L : Set (𝔼 n))) ≤ volume.real (C : Set (𝔼 n))) ↔
    ∃ μ ν : Measure (Metric.sphere (0 : 𝔼 n) 1),
      Convex.lpSurfaceAreaMeasure 1 C = μ + ν ∧
      (∫ u, u.1 ∂μ) = 0 ∧ (∫ u, u.1 ∂ν) = 0 ∧
      (∀ᵐ u ∂μ, C.innerSupportFun u.1 = K.innerSupportFun u.1) ∧
      (∀ᵐ u ∂ν, C.innerSupportFun u.1 = L.innerSupportFun u.1) := by
  rw [maximum_iff K L C hC h₀ hn, BalancedContacts]
  refine exists_congr fun μ => exists_congr fun ν => ?_
  rw [moment μ, moment ν]
  rfl

end Centered

/-! ## Removal of the choice of origin -/

include hC in
private theorem translated_inter (x : 𝔼 n) :
    ((x +ᵥ C) : Set (𝔼 n)) = ((x +ᵥ K) : Set (𝔼 n)) ∩ ((x +ᵥ L) : Set (𝔼 n)) := by
  rw [ConvexBody.coe_vadd, hC, vadd_set_inter, ConvexBody.coe_vadd, ConvexBody.coe_vadd]

private theorem translated_interior {x : 𝔼 n} (hx : x ∈ interior (C : Set (𝔼 n))) :
    0 ∈ interior ((-x +ᵥ C) : Set (𝔼 n)) := by
  rw [ConvexBody.coe_vadd, interior_vadd]
  exact mem_vadd_set.mpr ⟨x, hx, neg_add_cancel _⟩

private theorem translated_volume (x : 𝔼 n) :
    volume.real ((x +ᵥ C) : Set (𝔼 n)) = volume.real (C : Set (𝔼 n)) := by
  rw [Measure.real, ConvexBody.coe_vadd, measure_vadd]
  rfl

private theorem translated_overlap (x z : 𝔼 n) :
    volume.real (((x +ᵥ K) : Set (𝔼 n)) ∩ shift z ((x +ᵥ L) : Set (𝔼 n))) =
    volume.real ((K : Set (𝔼 n)) ∩ shift z (L : Set (𝔼 n))) := by
  rw [ConvexBody.coe_vadd, ConvexBody.coe_vadd]
  change volume.real ((x +ᵥ (K : Set (𝔼 n))) ∩ (z +ᵥ x +ᵥ (L : Set (𝔼 n)))) =
    volume.real ((K : Set (𝔼 n)) ∩ (z +ᵥ (L : Set (𝔼 n))))
  rw [vadd_comm z x, ← vadd_set_inter, Measure.real, measure_vadd]
  rfl

variable (hi : (interior (C : Set (𝔼 n))).Nonempty)
include hn hC hi

/-- The right derivative of the translated overlap. The strict contact
set contributes the linear velocity. At a common normal the smaller of
zero and this velocity enters the integral. -/
theorem intersection_has_right_derivative (z : 𝔼 n) :
    HasDerivWithinAt
      (fun t : ℝ => volume.real ((K : Set (𝔼 n)) ∩ shift (t • z) (L : Set (𝔼 n))))
      ((∫ u in {u | L.innerSupportFun u.1 < K.innerSupportFun u.1},
          ⟪z, u.1⟫ ∂ConvexBody.areaMeasure (n - 1) C) +
       ∫ u in {u | L.innerSupportFun u.1 = K.innerSupportFun u.1},
          min 0 ⟪z, u.1⟫ ∂ConvexBody.areaMeasure (n - 1) C) (Ioi 0) 0 := by
  obtain ⟨x, hx⟩ := hi
  have h := centered_derivative hn _ _ _ (translated_inter K L C hC (-x))
    (translated_interior C hx) z
  simpa only [translated_overlap, ConvexBody.areaMeasure_vadd, ConvexBody.innerSupportFun_vadd,
    add_lt_add_iff_left, add_right_inj] using h

/-- Maximum intersection is equivalent to a balanced contact decomposition
of the surface area measure of the intersection (Proposition 1.8).
The intersection has nonempty interior. No differentiability
of the boundaries, strict convexity or uniqueness of position is required. -/
theorem maximum_iff_balanced_area :
    (∀ z : 𝔼 n,
      volume.real ((K : Set (𝔼 n)) ∩ shift z (L : Set (𝔼 n))) ≤ volume.real (C : Set (𝔼 n))) ↔
    ∃ μ ν : Measure (Metric.sphere (0 : 𝔼 n) 1),
      ConvexBody.areaMeasure (n - 1) C = μ + ν ∧
      (∫ u, u.1 ∂μ) = 0 ∧ (∫ u, u.1 ∂ν) = 0 ∧
      EqOn (fun u => C.innerSupportFun u.1) (fun u => K.innerSupportFun u.1) μ.support ∧
      EqOn (fun u => C.innerSupportFun u.1) (fun u => L.innerSupportFun u.1) ν.support := by
  obtain ⟨x, hx⟩ := hi
  have h := centered_iff hn _ _ _ (translated_inter K L C hC (-x)) (translated_interior C hx)
  simpa only [translated_overlap, translated_volume, ConvexBody.areaMeasure_vadd, EqOn,
    ConvexBody.innerSupportFun_vadd, add_right_inj] using h

end Dar
