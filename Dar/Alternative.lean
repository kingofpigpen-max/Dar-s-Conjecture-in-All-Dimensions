module

public import Dar.Model
public import Dar.Normalization
import TauCeti.Analysis.Convex.Measure

@[expose] public section

/-!
# A dual formulation of the overlap inequality

The functional below is the polar of the volume radius. It is evaluated
on finite balanced measures on the unit sphere. A failure of Dar's
inequality produces three such measures on which the product estimate
for the polar fails. This construction uses no minimizing pair.
-/

open MeasureTheory Set Convex
open scoped Pointwise NNReal RealInnerProductSpace

namespace Dar.Dual
open Competitor

variable {n : ℕ} {X Y : ConvexBody (E n)} {σ μ ν : Measure (U n)}

def Balanced (σ : Measure (U n)) : Prop :=
  (∫ u : U n, (u : E n) ∂σ) = 0

noncomputable def size (X : ConvexBody (E n)) : ℝ :=
  volume.real (X : Set (E n)) ^ (n : ℝ)⁻¹

noncomputable def pair (σ : Measure (U n)) (X : ConvexBody (E n)) : ℝ :=
  (n : ℝ)⁻¹ * ∫ u, h X u ∂σ

/-- The ratio is unchanged by positive dilation of the test body. -/
noncomputable def polar (σ : Measure (U n)) : ℝ :=
  sInf {r | ∃ X : ConvexBody (E n), (0 : E n) ∈ interior (X : Set (E n)) ∧
    pair σ X / size X = r}

private theorem vol_pos (hx : (0 : E n) ∈ interior (X : Set (E n))) :
    0 < volume.real (X : Set (E n)) :=
  ENNReal.toReal_pos ((isOpen_interior.measure_pos volume ⟨_, hx⟩).trans_le
    (measure_mono interior_subset)).ne' X.isCompact.measure_lt_top.ne

theorem size_pos (hx : (0 : E n) ∈ interior (X : Set (E n))) : 0 < size X :=
  Real.rpow_pos_of_pos (vol_pos hx) _

theorem pair_nonneg (σ : Measure (U n)) (hx : (0 : E n) ∈ interior (X : Set (E n))) :
    0 ≤ pair σ X := by
  refine mul_nonneg (by positivity) (integral_nonneg fun u => ?_)
  have h₀ : (0 : E n) ∈ X := interior_subset hx
  simpa only [inner_zero_left, Pi.zero_apply, h] using ConvexBody.inner_le_innerSupportFun u.val h₀

private theorem probe_int (X : ConvexBody (E n)) (σ : Measure (U n)) [IsFiniteMeasure σ] :
    Integrable (h X) σ :=
  (continuous_innerSupportFun_sphere X).integrable_of_hasCompactSupport
    (isClosed_tsupport _).isCompact

theorem pair_add (σ μ : Measure (U n)) [IsFiniteMeasure σ] [IsFiniteMeasure μ]
    (X : ConvexBody (E n)) : pair (σ + μ) X = pair σ X + pair μ X := by
  unfold pair
  rw [integral_add_measure (probe_int _ _) (probe_int _ _), mul_add]

theorem pair_smul (c : ℝ≥0) (σ : Measure (U n)) (X : ConvexBody (E n)) :
    pair (c • σ) X = c * pair σ X := by
  unfold pair
  rw [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul, mul_left_comm]

theorem pair_sum (σ : Measure (U n)) [IsFiniteMeasure σ] (X Y : ConvexBody (E n)) :
    pair σ (X + Y) = pair σ X + pair σ Y := by
  have he : h (X + Y) = fun u => h X u + h Y u := funext fun u =>
    ConvexBody.innerSupportFun_add _ _ u.val
  unfold pair
  rw [he, integral_add (probe_int _ _) (probe_int _ _), mul_add]

theorem pair_self (hn : 0 < n) (hx : (0 : E n) ∈ interior (X : Set (E n))) :
    pair (area X) X = volume.real (X : Set (E n)) := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hself := inv_finrank_mul_integral_rpow_lpSurfaceAreaMeasure_self 1 X hx
  simp only [Real.rpow_one, finrank_euclideanSpace_fin] at hself
  exact hself

theorem polar_nonneg (σ : Measure (U n)) : 0 ≤ polar σ := by
  refine Real.sInf_nonneg ?_
  rintro _ ⟨X, hx, rfl⟩
  exact div_nonneg (pair_nonneg _ hx) (size_pos hx).le

theorem polar_le (σ : Measure (U n)) (hx : (0 : E n) ∈ interior (X : Set (E n))) :
    polar σ * size X ≤ pair σ X := by
  rw [← le_div_iff₀ (size_pos hx)]
  refine csInf_le ⟨0, ?_⟩ ⟨X, hx, rfl⟩
  rintro _ ⟨Y, hy, rfl⟩
  exact div_nonneg (pair_nonneg _ hy) (size_pos hy).le

theorem le_polar (hx : (0 : E n) ∈ interior (X : Set (E n))) {c : ℝ}
    (h : ∀ Y : ConvexBody (E n), (0 : E n) ∈ interior (Y : Set (E n)) →
      c * size Y ≤ pair σ Y) : c ≤ polar σ := by
  refine le_csInf ⟨_, X, hx, rfl⟩ ?_
  rintro _ ⟨Y, hy, rfl⟩
  exact (le_div_iff₀ (size_pos hy)).mpr (h Y hy)

theorem polar_area (hn : 0 < n) (hx : (0 : E n) ∈ interior (X : Set (E n))) :
    polar (area X) = size X ^ (n-1) := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hs : size X ^ n = volume.real (X : Set (E n)) :=
    Real.rpow_inv_natCast_pow (vol_pos hx).le hn.ne'
  apply le_antisymm
  · apply le_of_mul_le_mul_right _ (size_pos hx)
    rw [← pow_succ, Nat.sub_add_cancel hn, hs, ← pair_self hn hx]
    exact polar_le _ hx
  · apply le_polar hx
    intro Y hy
    apply le_of_pow_le_pow_left₀ hn.ne' (pair_nonneg _ hy)
    have hfirst := classical_minkowski_first_inequality_lpSurfaceAreaMeasure_one X Y hx
    rw [finrank_euclideanSpace_fin] at hfirst
    rw [mul_pow, ← pow_mul, Nat.mul_comm, pow_mul, hs,
      show size Y ^ n = volume.real (Y : Set (E n)) from
        Real.rpow_inv_natCast_pow (vol_pos hy).le hn.ne']
    exact hfirst

/-- The product inequality for three balanced measures. It involves
neither intersections nor sums of convex bodies. -/
def ProductEstimate (n : ℕ) : Prop :=
  ∀ σ μ ν : Measure (U n), IsFiniteMeasure σ → IsFiniteMeasure μ → IsFiniteMeasure ν →
    Balanced σ → Balanced μ → Balanced ν →
    polar σ * (polar σ + polar (μ + ν)) ≤ polar (σ + μ) * polar (σ + ν)

theorem Balanced.smul (hb : Balanced σ) (c : ℝ≥0) : Balanced (c • σ) := by
  unfold Balanced at *
  rw [integral_smul_nnreal_measure, hb, smul_zero]

theorem smul_polar_le (hx : (0 : E n) ∈ interior (X : Set (E n)))
    (c : ℝ≥0) (σ : Measure (U n)) : c * polar σ ≤ polar (c • σ) := by
  apply le_polar hx
  intro Y hy
  rw [mul_assoc, pair_smul]
  exact mul_le_mul_of_nonneg_left (polar_le σ hy) c.coe_nonneg

private theorem unit_area (hn : 0 < n) (hx : (0 : E n) ∈ interior (X : Set (E n))) :
    ∃ σ : Measure (U n), IsFiniteMeasure σ ∧ Balanced σ ∧ 1 ≤ polar σ ∧
      pair σ X = size X := by
  let c : ℝ≥0 := ⟨(size X ^ (n-1))⁻¹, (inv_pos.mpr (pow_pos (size_pos hx) _)).le⟩
  have : IsFiniteMeasure (area X) := isFiniteMeasure_lpSurfaceAreaMeasure 1 X
  have hb : Balanced (area X) := integral_coe_lpSurfaceAreaMeasure_one_eq_zero X
  refine ⟨c • area X, inferInstance, hb.smul c, ?_, ?_⟩
  · refine le_trans ?_ (smul_polar_le hx c (area X))
    rw [polar_area hn hx]
    exact (inv_mul_cancel₀ (pow_pos (size_pos hx) (n-1)).ne').symm.le
  · rw [pair_smul, pair_self hn hx]
    change (size X ^ (n-1))⁻¹ * _ = _
    apply mul_left_cancel₀ (pow_pos (size_pos hx) (n-1)).ne'
    rw [mul_inv_cancel_left₀ (pow_pos (size_pos hx) _).ne', ← pow_succ, Nat.sub_add_cancel hn]
    exact (Real.rpow_inv_natCast_pow (vol_pos hx).le hn.ne').symm

private theorem unit_bound (hn : 0 < n) (hp : ProductEstimate n)
    {P : Bodies n} {K L C : ConvexBody (E n)} (pos : Position P K L C) (hm : P.M = 1) :
    P.Bound := by
  have hi := pos.inside
  rw [pos.inter, interior_inter] at hi
  have hiD : (0 : E n) ∈ interior (↑(K+L) : Set (E n)) := by
    rw [ConvexBody.coe_add]
    exact (interior_maximal (add_subset_add interior_subset interior_subset)
      isOpen_interior.add_right) ⟨0, hi.1, 0, hi.2, zero_add _⟩
  obtain ⟨μ, ν, hc, hc'⟩ := pos.contacts hn
  obtain ⟨σ, hσ, hb, hs, hd⟩ := unit_area hn hiD
  have := hc.finite
  have := hc'.finite
  have ha : 1 ≤ size K := Real.one_le_rpow (by
    rw [pos.left, ← hm]; exact P.max_le.1) (by positivity)
  have hb' : 1 ≤ size L := Real.one_le_rpow (by
    rw [pos.right, ← hm]; exact P.max_le.2) (by positivity)
  have hab := one_le_mul_of_one_le_of_one_le ha hb'
  let t : ℝ≥0 := ⟨size K * size L - 1, sub_nonneg.mpr hab⟩
  have hβ : (t : ℝ) ≤ polar (t • μ + t • ν) := by
    rw [← smul_add, ← hc.split]
    refine le_trans ?_ (smul_polar_le pos.inside t (area C))
    rw [polar_area hn pos.inside, size, pos.unit, Real.one_rpow, one_pow, mul_one]
  have hl := hp σ (t • μ) (t • ν) hσ inferInstance inferInstance hb
    (Balanced.smul (show Balanced μ from hc'.balance) t)
    (Balanced.smul (show Balanced ν from hc.balance) t)
  have hprod : size K * size L ≤ polar (σ + t • μ) * polar (σ + t • ν) := by
    refine le_trans ?_ hl
    have ht : size K * size L = 1 * (1 + (t : ℝ)) := by
      change _ = 1 * (1 + (size K * size L - 1))
      ring
    rw [ht]
    exact mul_le_mul hs (add_le_add hs hβ) (by positivity) (polar_nonneg _)
  have hcontact : pair μ K + pair ν L = 1 := by
    have he := pair_self hn pos.inside
    rw [pos.unit, hc.split, pair_add] at he
    unfold pair at he ⊢
    rwa [integral_congr_ae hc.left, integral_congr_ae hc.right] at he
  have hbudget : polar (σ + t • μ) * size K + polar (σ + t • ν) * size L ≤
      size (K + L) + (t : ℝ) := by
    refine (add_le_add (polar_le _ hi.1) (polar_le _ hi.2)).trans_eq ?_
    rw [pair_add, pair_add, pair_smul, pair_smul, ← hd, pair_sum]
    linear_combination (t : ℝ) * hcontact
  have hp' : (size K * size L) ^ 2 ≤
      (polar (σ + t • μ) * size K) * (polar (σ + t • ν) * size L) := by
    rw [mul_mul_mul_comm, sq]
    exact mul_le_mul_of_nonneg_right hprod (zero_le_one.trans hab)
  have ha' := mul_nonneg (polar_nonneg (σ + t • μ)) (size_pos hi.1).le
  have hb'' := mul_nonneg (polar_nonneg (σ + t • ν)) (size_pos hi.2).le
  have hav : 2 * (size K * size L) ≤
      polar (σ + t • μ) * size K + polar (σ + t • ν) * size L := by
    apply le_of_sq_le_sq _ (add_nonneg ha' hb'')
    nlinarith only [hp', sq_nonneg (polar (σ + t • μ) * size K - polar (σ + t • ν) * size L)]
  have hfin : 1 + size K * size L ≤ size (K + L) := by
    change _ ≤ size (K + L) + (size K * size L - 1) at hbudget
    linarith only [hbudget, hav]
  unfold size at hfin
  rw [pos.left, pos.right, pos.sum] at hfin
  rw [Bodies.Bound, hm, Real.one_rpow, div_one,
    Real.mul_rpow measureReal_nonneg measureReal_nonneg]
  exact hfin

/-- Normalize each quotient by a common homothety and optimize the weight.
The reduction has no dimension induction or Euler characteristic input. -/
theorem ProductEstimate.bound (hp : ProductEstimate n) (hn : 0 < n) (P : Bodies n) :
    P.Bound := by
  apply (P.bound_iff hn).mpr
  intro w hw hw'
  obtain ⟨Q, _, hq, he⟩ := P.exists_centered w
  obtain ⟨R, _, hr, he'⟩ := Q.exists_unit_overlap hn w hq
  obtain ⟨K, L, C, pos⟩ := R.position hn hr
  rw [← he, ← he']
  exact (R.bound_iff hn).mp (unit_bound hn hp pos hr) w hw hw'


private theorem pair_mono (σ : Measure (U n)) [IsFiniteMeasure σ]
    (hxy : (X : Set (E n)) ⊆ (Y : Set (E n))) : pair σ X ≤ pair σ Y := by
  refine mul_le_mul_of_nonneg_left (integral_mono (probe_int _ _) (probe_int _ _) ?_)
    (by positivity)
  intro u
  change X.innerSupportFun u.val ≤ Y.innerSupportFun u.val
  apply ConvexBody.innerSupportFun_le_iff.mpr
  exact fun _ hx => ConvexBody.inner_le_innerSupportFun _ (hxy hx)

private theorem pair_translate [IsFiniteMeasure σ] (hb : Balanced σ) (x : E n)
    (X : ConvexBody (E n)) : pair σ (x +ᵥ X) = pair σ X := by
  have hu : Integrable (fun u : U n => (u : E n)) σ :=
    continuous_subtype_val.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  have he : h (x +ᵥ X) = fun u => ⟪x, u.val⟫ + h X u := funext fun u =>
    ConvexBody.innerSupportFun_vadd _ _ _
  unfold pair
  unfold Balanced at hb
  rw [he, integral_add (hu.const_inner x) (probe_int _ _), integral_inner hu, hb,
    inner_zero_right, zero_add]

private theorem pair_dilate {r : ℝ} (hr : 0 < r) (σ : Measure (U n)) (X : ConvexBody (E n)) :
    pair σ (r • X) = r * pair σ X := by
  have he : h (r • X) = fun u => r * h X u := funext fun u =>
    ConvexBody.innerSupportFun_smul hr.le _ _
  unfold pair
  rw [he, integral_const_mul, mul_left_comm]

private theorem size_dilate (hn : 0 < n) {r : ℝ} (hr : 0 < r) (X : ConvexBody (E n)) :
    size (r • X) = r * size X := by
  unfold size
  rw [ConvexBody.coe_smul, Measure.real, Measure.addHaar_smul_of_nonneg volume hr.le,
    finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_pos hr _).le,
    Real.mul_rpow (pow_pos hr _).le ENNReal.toReal_nonneg, Real.pow_rpow_inv_natCast hr.le hn.ne']
  rfl

private theorem inside_dilate (hx : (0 : E n) ∈ interior (X : Set (E n)))
    {r : ℝ} (hr : 0 < r) : (0 : E n) ∈ interior (↑(r • X) : Set (E n)) := by
  rw [ConvexBody.coe_smul, interior_smul₀ hr.ne']
  exact ⟨0, hx, smul_zero _⟩

private theorem square_lower {a b u v m d p q : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (ha : 0 < a) (hb : 0 < b) (hm : 0 < m)
    (hd : m + a*b/m ≤ d) (h : p*d + q*m ≤ u+v) :
    4 * (p * (p+q)) * (a*b) ≤ (u+v)^2 := by
  have h' : p*(a*b/m) + (p+q)*m ≤ u+v := by
    linarith only [h, mul_le_mul_of_nonneg_left hd hp]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h' 2)
  have he := div_mul_cancel₀ (a*b) hm.ne'
  linear_combination -4*p*(p+q)*he + sq_nonneg (p*(a*b/m) - (p+q)*m)

variable [IsFiniteMeasure σ] [IsFiniteMeasure μ] [IsFiniteMeasure ν]

private theorem test_square (dar : ∀ Q : Bodies n, Q.Bound)
    (hμ : Balanced μ) (hν : Balanced ν) (σ : Measure (U n)) [IsFiniteMeasure σ]
    (hx : (0 : E n) ∈ interior (X : Set (E n))) (hy : (0 : E n) ∈ interior (Y : Set (E n))) :
    4 * (polar σ * (polar σ + polar (μ+ν))) * (size X * size Y) ≤
      (pair (σ+μ) X + pair (σ+ν) Y)^2 := by
  obtain ⟨P, z, Z, hp, hs, hm, hz⟩ :=
    candidate (show IsOriginConvexBody (X : Set (E n)) from ⟨X.isCompact, X.convex, hx⟩)
      (show IsOriginConvexBody (Y : Set (E n)) from ⟨Y.isCompact, Y.convex, hy⟩)
  have hb := dar P
  change _ + P.volumes.prodVol ^ (n : ℝ)⁻¹ / _ ≤ P.volumes.sumVol ^ (n : ℝ)⁻¹ at hb
  rw [hm, hp, hs, ← ConvexBody.coe_add, Real.mul_rpow measureReal_nonneg measureReal_nonneg] at hb
  have hv : 0 < volume.real (Z : Set (E n)) := hm ▸ P.posM
  refine square_lower (polar_nonneg σ) (polar_nonneg (μ+ν)) (size_pos hx) (size_pos hy)
    (Real.rpow_pos_of_pos hv _) hb ?_
  have hi : (0 : E n) ∈ interior (↑(X+Y) : Set (E n)) := by
    rw [ConvexBody.coe_add]
    exact (interior_maximal (add_subset_add interior_subset interior_subset)
      isOpen_interior.add_right) ⟨0, hx, 0, hy, zero_add _⟩
  obtain ⟨x, hxi⟩ := (Z.convex.addHaar_pos_iff_interior_nonempty
    (μ := volume)).mp (ENNReal.toReal_pos_iff.mp hv).1
  have hzi : (0 : E n) ∈ interior (↑((-x) +ᵥ Z) : Set (E n)) := by
    rw [ConvexBody.coe_vadd, interior_vadd]
    exact ⟨x, hxi, neg_add_cancel _⟩
  have hzm := polar_le (μ+ν) hzi
  have he : size ((-x) +ᵥ Z) = size Z := by
    unfold size
    rw [ConvexBody.coe_vadd, Measure.real, measure_vadd]
    rfl
  rw [he, pair_add, pair_translate hμ, pair_translate hν] at hzm
  have h₁ := pair_mono μ (X := Z) (Y := X) (by rw [hz]; exact inter_subset_left)
  have h₂ := pair_mono ν (X := Z) (Y := z +ᵥ Y)
    (by rw [hz, ConvexBody.coe_vadd]; exact inter_subset_right)
  rw [pair_translate hν] at h₂
  have hD := polar_le σ hi
  rw [pair_sum] at hD
  rw [pair_add, pair_add]
  change polar σ * size (X+Y) + polar (μ+ν) * size Z ≤ _
  linarith only [hzm, h₁, h₂, hD]

private theorem polar_mono (σ μ : Measure (U n)) [IsFiniteMeasure σ] [IsFiniteMeasure μ]
    (hx : (0 : E n) ∈ interior (X : Set (E n))) : polar σ ≤ polar (σ + μ) := by
  apply le_polar hx
  intro Y hy
  rw [pair_add]
  exact (polar_le _ hy).trans (le_add_of_nonneg_right (pair_nonneg μ hy))

private theorem test_product (hn : 0 < n) (dar : ∀ Q : Bodies n, Q.Bound)
    (hμ : Balanced μ) (hν : Balanced ν) (hs : 0 < polar σ)
    (hx : (0 : E n) ∈ interior (X : Set (E n))) (hy : (0 : E n) ∈ interior (Y : Set (E n))) :
    polar σ * (polar σ + polar (μ+ν)) * (size X * size Y) ≤
      pair (σ+μ) X * pair (σ+ν) Y := by
  have hu := (mul_pos (hs.trans_le (polar_mono σ μ hx)) (size_pos hx)).trans_le
    (polar_le (σ+μ) hx)
  have hv := (mul_pos (hs.trans_le (polar_mono σ ν hy)) (size_pos hy)).trans_le
    (polar_le (σ+ν) hy)
  have h := test_square dar hμ hν σ (inside_dilate hx hv) (inside_dilate hy hu)
  rw [size_dilate hn hv, size_dilate hn hu, pair_dilate hv, pair_dilate hu] at h
  apply le_of_mul_le_mul_left _ (show 0 < 4 * (pair (σ+μ) X * pair (σ+ν) Y) by positivity)
  convert h using 1 <;> ring

/-- Dar in a fixed dimension implies the dual estimate for all finite
balanced measures, including ones supported on proper subspaces. -/
theorem of_bound (hn : 0 < n) (dar : ∀ Q : Bodies n, Q.Bound) : ProductEstimate n := by
  intro σ μ ν hσ hμ hν _ hm hn'
  let B : ConvexBody (E n) :=
    ⟨Metric.closedBall 0 1, convex_closedBall _ _, isCompact_closedBall _ _,
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩
  have hi : (0 : E n) ∈ interior (B : Set (E n)) :=
    (interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball)
      (Metric.mem_ball_self zero_lt_one)
  rcases (polar_nonneg σ).eq_or_lt with h | h
  · rw [← h, zero_mul]
    exact mul_nonneg (polar_nonneg _) (polar_nonneg _)
  have hv := h.trans_le (polar_mono σ ν hi)
  rw [← div_le_iff₀ hv]
  apply le_polar hi
  intro X hx
  have hu := (mul_pos (h.trans_le (polar_mono σ μ hx)) (size_pos hx)).trans_le
    (polar_le (σ+μ) hx)
  rw [div_mul_eq_mul_div, div_le_iff₀ hv, mul_comm (pair (σ+μ) X), ← div_le_iff₀ hu]
  apply le_polar hi
  intro Y hy
  rw [div_mul_eq_mul_div, div_le_iff₀ hu, mul_assoc _ (size X), mul_comm (pair (σ+ν) Y)]
  exact test_product hn dar hm hn' h hx hy

/-- An equivalence in each positive dimension, independent of any
inductive or topological hypothesis. -/
theorem product_iff (hn : 0 < n) :
    ProductEstimate n ↔ ∀ Q : Bodies n, Q.Bound :=
  ⟨fun hp => hp.bound hn, of_bound hn⟩

/-- The dual estimate holds unconditionally in the plane. -/
theorem plane : ProductEstimate 2 := of_bound (by decide) Bodies.planar

end Dar.Dual
