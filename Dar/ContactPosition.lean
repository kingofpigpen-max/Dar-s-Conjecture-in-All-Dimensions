module

public import Dar.Contact
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Measure.Support

@[expose] public section

/-!
# Maximum intersection and balanced contact measures

The geometric inputs are the first variation of translated intersection
volume, concavity of its nth root on segments with positive endpoints,
and the balance and support properties of the total area measure.
We prove the criterion of Proposition 1.8 from these inputs.
-/

open MeasureTheory Set Filter
open scoped Topology Pointwise

namespace Dar

variable {n : ℕ} {X : Type*} [MetricSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

/-- The strict and common parts in the right derivative of the overlap. -/
noncomputable def contactSlope (S : Measure X) (u : X → Space n) (hK hL : X → ℝ)
    (z : Space n) : ℝ :=
  (∫ x in {x | hL x < hK x}, ∑ i, z i * u x i ∂S) +
    ∫ x in {x | hL x = hK x}, min 0 (∑ i, z i * u x i) ∂S

/-- Balance and the two support equalities, expressed almost everywhere
with respect to the corresponding parts of S. -/
def BalancedContacts (S : Measure X) (u : X → Space n) (hC hK hL : X → ℝ) : Prop :=
  ∃ μ ν : Measure X, S = μ + ν ∧ (∫ x, u x ∂μ) = 0 ∧ (∫ x, u x ∂ν) = 0 ∧
    (∀ᵐ x ∂μ, hC x = hK x) ∧ (∀ᵐ x ∂ν, hC x = hL x)

/-- The support consists of those points at which every neighborhood
has positive measure. -/
abbrev contactSupport (μ : Measure X) : Set X := μ.support

private theorem ae_eq_iff_support (μ : Measure X) [IsFiniteMeasure μ]
    {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∀ᵐ x ∂μ, f x = g x) ↔ EqOn f g (contactSupport μ) := by
  constructor
  · intro h x hx
    exact Measure.support_subset_of_isClosed (isClosed_eq hf hg) h hx
  · intro h
    filter_upwards [Measure.support_mem_ae_of_regular (μ := μ)] with x hx
    exact h hx

/-- For continuous support functions the measure formulation is equivalent
to the pointwise equalities on the two supports in Proposition 1.8. -/
theorem balanced_contacts_iff_support (S : Measure X) [IsFiniteMeasure S]
    (u : X → Space n) {hC hK hL : X → ℝ}
    (hc : Continuous hC) (hk : Continuous hK) (hl : Continuous hL) :
    BalancedContacts S u hC hK hL ↔
      ∃ μ ν : Measure X, S = μ + ν ∧ (∫ x, u x ∂μ) = 0 ∧ (∫ x, u x ∂ν) = 0 ∧
        EqOn hC hK (contactSupport μ) ∧ EqOn hC hL (contactSupport ν) := by
  unfold BalancedContacts
  refine exists_congr fun μ => exists_congr fun ν => and_congr_right fun hsum => ?_
  have : IsFiniteMeasure μ := isFiniteMeasure_of_le S
    ((Measure.le_add_right le_rfl).trans_eq hsum.symm)
  have : IsFiniteMeasure ν := isFiniteMeasure_of_le S
    ((Measure.le_add_left le_rfl).trans_eq hsum.symm)
  rw [ae_eq_iff_support μ hc hk, ae_eq_iff_support ν hc hl]

namespace Contact

private theorem integrable_on_compact {E : Type*} [NormedAddCommGroup E]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → E} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (isClosed_tsupport f).isCompact

private theorem integral_direction (μ : Measure X) [IsFiniteMeasure μ]
    {u : X → Space n} (hu : Continuous u) (z : Space n) :
    (∫ x, ∑ i, z i * u x i ∂μ) = ∑ i, z i * (∫ x, u x ∂μ) i := by
  have hi : Integrable u μ := integrable_on_compact hu
  have hc (i : Fin n) : Continuous (fun x => z i * u x i) :=
    continuous_const.mul ((continuous_apply i).comp hu)
  rw [integral_finsetSum (f := fun i x => z i * u x i)
    Finset.univ (fun i _ => integrable_on_compact (hc i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  let p : Space n →L[ℝ] ℝ := ContinuousLinearMap.proj i
  rw [integral_const_mul]
  exact congrArg (fun a => z i * a) (p.integral_comp_comm hi)

private theorem split_of_nonpos (S : Measure X) [IsFiniteMeasure S]
    {u : X → Space n} (hu : Continuous u) {hC hK hL : X → ℝ}
    (hk : Continuous hK) (hl : Continuous hL)
    (hc : ∀ᵐ x ∂S, hC x = min (hK x) (hL x)) (hb : (∫ x, u x ∂S) = 0)
    (hd : ∀ z, contactSlope S u hK hL z ≤ 0) : BalancedContacts S u hC hK hL := by
  let A := {x | hK x < hL x}
  let B := {x | hL x < hK x}
  let T := {x | hL x = hK x}
  have hA : MeasurableSet A := measurableSet_lt hk.measurable hl.measurable
  have hB : MeasurableSet B := measurableSet_lt hl.measurable hk.measurable
  have hT : MeasurableSet T := (isClosed_eq hl hk).measurableSet
  have hdis : Disjoint B T := Set.disjoint_left.mpr fun _ h => (ne_of_lt h)
  have hcomp : Aᶜ = B ∪ T := by
    ext x
    change ¬ hK x < hL x ↔ hL x < hK x ∨ hL x = hK x
    rw [not_lt, le_iff_lt_or_eq]
  -- The L-only part is fixed. The chosen common part must cancel its moment.
  let v := -(∫ x in B, u x ∂S)
  have hdir (z : Space n) :
      (∫ x in T, min 0 (∑ i, z i * u x i) ∂S) ≤ ∑ i, z i * v i := by
    have hz := hd z
    unfold contactSlope at hz
    rw [integral_direction _ hu z] at hz
    simp only [v, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
    linarith only [hz]
  obtain ⟨τ, ρ, hsplit, hτ⟩ := contact_split (S.restrict T) u hu v hdir
  have ht : τ ≤ S.restrict T := (Measure.le_add_right le_rfl).trans_eq hsplit
  have hr : ρ ≤ S.restrict T := (Measure.le_add_left le_rfl).trans_eq hsplit
  have := isFiniteMeasure_of_le _ ht
  have := isFiniteMeasure_of_le _ hr
  let μ := S.restrict A + ρ
  let ν := S.restrict B + τ
  have hsum : S = μ + ν := by
    calc
      S = S.restrict A + S.restrict Aᶜ := (Measure.restrict_add_restrict_compl hA).symm
      _ = S.restrict A + (S.restrict B + (τ + ρ)) := by
        rw [hcomp, Measure.restrict_union hdis hT, hsplit]
      _ = μ + ν := by unfold μ ν; ac_rfl
  have hν : (∫ x, u x ∂ν) = 0 := by
    unfold ν
    rw [integral_add_measure (integrable_on_compact hu) (integrable_on_compact hu), hτ]
    exact add_neg_cancel _
  have hμ : (∫ x, u x ∂μ) = 0 := by
    rw [hsum, integral_add_measure (integrable_on_compact hu) (integrable_on_compact hu),
      hν, add_zero] at hb
    exact hb
  have hcommon : ∀ᵐ x ∂S.restrict T, hC x = hK x ∧ hC x = hL x := by
    filter_upwards [ae_restrict_of_ae (s := T) hc, ae_restrict_mem (μ := S) hT] with x hx he
    change hL x = hK x at he
    exact ⟨hx.trans (min_eq_left he.ge), hx.trans (min_eq_right he.le)⟩
  refine ⟨μ, ν, hsum, hμ, hν, ae_add_measure_iff.mpr ⟨?_, ?_⟩,
    ae_add_measure_iff.mpr ⟨?_, ?_⟩⟩
  · filter_upwards [ae_restrict_of_ae (s := A) hc, ae_restrict_mem (μ := S) hA] with x hx ha
    exact hx.trans (min_eq_left (le_of_lt ha))
  · exact ae_mono hr (hcommon.mono fun _ hx => hx.1)
  · filter_upwards [ae_restrict_of_ae (s := B) hc, ae_restrict_mem (μ := S) hB] with x hx hb'
    exact hx.trans (min_eq_right (le_of_lt hb'))
  · exact ae_mono ht (hcommon.mono fun _ hx => hx.2)

-- On the K part the translation integrand is at most zero. On the
-- L part it is at most z ⋅ u, whose integral vanishes by balance.
private theorem nonpos_of_split (S : Measure X) [IsFiniteMeasure S]
    {u : X → Space n} (hu : Continuous u) {hC hK hL : X → ℝ}
    (hk : Continuous hK) (hl : Continuous hL)
    (hc : ∀ᵐ x ∂S, hC x = min (hK x) (hL x))
    (h : BalancedContacts S u hC hK hL) (z : Space n) : contactSlope S u hK hL z ≤ 0 := by
  obtain ⟨μ, ν, hsum, _, hν, hμK, hνL⟩ := h
  have : IsFiniteMeasure μ := isFiniteMeasure_of_le S
    ((Measure.le_add_right le_rfl).trans_eq hsum.symm)
  have : IsFiniteMeasure ν := isFiniteMeasure_of_le S
    ((Measure.le_add_left le_rfl).trans_eq hsum.symm)
  let B := {x | hL x < hK x}
  let T := {x | hL x = hK x}
  let f : X → ℝ := fun x => ∑ i, z i * u x i
  let g : X → ℝ := fun x => min 0 (f x)
  let D := B.indicator f + T.indicator g
  have hB : MeasurableSet B := measurableSet_lt hl.measurable hk.measurable
  have hT : MeasurableSet T := (isClosed_eq hl hk).measurableSet
  have hf : Continuous f :=
    continuous_finsetSum _ fun i _ => continuous_const.mul ((continuous_apply i).comp hu)
  have hg : Continuous g := continuous_const.min hf
  have hi (ξ : Measure X) [IsFiniteMeasure ξ] : Integrable D ξ :=
    ((integrable_on_compact hf).indicator hB).add ((integrable_on_compact hg).indicator hT)
  have he : contactSlope S u hK hL z = ∫ x, D x ∂S := by
    change _ = ∫ x, B.indicator f x + T.indicator g x ∂S
    rw [integral_add ((integrable_on_compact hf).indicator hB)
      ((integrable_on_compact hg).indicator hT), integral_indicator hB, integral_indicator hT]
    rfl
  rw [hsum, ae_add_measure_iff] at hc
  have hKpart : (∫ x, D x ∂μ) ≤ 0 := by
    apply integral_nonpos_of_ae
    filter_upwards [hc.1, hμK] with x hm hx
    have hnot : x ∉ B := not_lt.mpr (min_eq_left_iff.mp (hm.symm.trans hx))
    change B.indicator f x + T.indicator g x ≤ 0
    rw [indicator_of_notMem hnot, zero_add]
    by_cases ht : x ∈ T
    · rw [indicator_of_mem ht]
      exact min_le_left _ _
    · rw [indicator_of_notMem ht]
  have hLpart : (∫ x, D x ∂ν) ≤ ∫ x, f x ∂ν := by
    apply integral_mono_ae (hi ν) (integrable_on_compact hf)
    filter_upwards [hc.2, hνL] with x hm hx
    change B.indicator f x + T.indicator g x ≤ f x
    rcases (min_eq_right_iff.mp (hm.symm.trans hx)).lt_or_eq with ht | ht
    · rw [indicator_of_mem (show x ∈ B from ht),
        indicator_of_notMem (show x ∉ T from ht.ne), add_zero]
    · rw [indicator_of_notMem (show x ∉ B from not_lt.mpr ht.ge),
        indicator_of_mem (show x ∈ T from ht), zero_add]
      exact min_le_right _ _
  have hfν : (∫ x, f x ∂ν) = 0 := by
    unfold f
    rw [integral_direction _ hu, hν]
    simp
  rw [he, hsum, integral_add_measure (hi μ) (hi ν)]
  exact add_nonpos hKpart (hLpart.trans_eq hfν)

end Contact

open Contact

/-- The directional criterion for a balanced decomposition of the area measure. -/
theorem balanced_contacts_iff (S : Measure X) [IsFiniteMeasure S]
    {u : X → Space n} (hu : Continuous u) {hC hK hL : X → ℝ}
    (hk : Continuous hK) (hl : Continuous hL)
    (hc : ∀ᵐ x ∂S, hC x = min (hK x) (hL x)) (hb : (∫ x, u x ∂S) = 0) :
    BalancedContacts S u hC hK hL ↔ ∀ z, contactSlope S u hK hL z ≤ 0 :=
  ⟨nonpos_of_split S hu hk hl hc, split_of_nonpos S hu hk hl hc hb⟩

/-! ## Translated intersections -/

/-- Volume of the intersection when the second body is translated by t z. -/
noncomputable def Bodies.overlapAlong (P : Bodies n) (z : Space n) (t : ℝ) : ℝ :=
  volume.real (P.K ∩ shift (t • z) P.L)

namespace Contact

private theorem overlap_zero (P : Bodies n) (z : Space n) :
    P.overlapAlong z 0 = volume.real (P.K ∩ P.L) := by
  simp [Bodies.overlapAlong, shift]

private theorem derivative_nonpos {f : ℝ → ℝ} {d : ℝ}
    (hd : HasDerivWithinAt f d (Ioi 0) 0) (hmax : ∀ t, f t ≤ f 0) : d ≤ 0 := by
  apply le_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' (show (0 : ℝ) ∉ Ioi 0 from lt_irrefl 0)).mp hd)
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  rw [slope_def_field, sub_zero]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hmax t)) (le_of_lt ht)

private theorem power_secant (hn : 0 < n) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (b - a) * a ^ (n - 1) ≤ b ^ n - a ^ n := by
  cases n with
  | zero => exact (lt_irrefl 0 hn).elim
  | succ k =>
    rw [Nat.succ_sub_one, sub_mul, pow_succ' b, pow_succ' a]
    exact sub_le_sub (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ ha hab k) (ha.trans hab)) le_rfl

-- If f(1) exceeded f(0), concavity of the nth root would give a
-- strictly positive lower bound for every secant slope from zero.
private theorem endpoint_le_of_nonpos (hn : 0 < n) {f : ℝ → ℝ} {d : ℝ}
    (hf : ∀ t, 0 ≤ f t) (h₀ : 0 < f 0)
    (hd : HasDerivWithinAt f d (Ioi 0) 0) (hd₀ : d ≤ 0)
    (hconc : ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun t => (f t) ^ ((n : ℝ)⁻¹))) :
    f 1 ≤ f 0 := by
  by_contra! h
  let r (t : ℝ) := (f t) ^ ((n : ℝ)⁻¹)
  have hp (t : ℝ) : r t ^ n = f t := Real.rpow_inv_natCast_pow (hf t) hn.ne'
  have hr : 0 < r 0 := Real.rpow_pos_of_pos h₀ _
  have hlt : r 0 < r 1 := Real.rpow_lt_rpow h₀.le h (by positivity)
  have hsec : (r 1 - r 0) * r 0 ^ (n - 1) ≤ d := by
    apply ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' (show (0 : ℝ) ∉ Ioi 0 from lt_irrefl 0)).mp hd)
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
    have hcomb := hconc.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
      (sub_nonneg.mpr ht.2) ht.1.le (sub_add_cancel 1 t)
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at hcomb
    have hline : t * (r 1 - r 0) ≤ r t - r 0 := by
      change (1 - t) * r 0 + t * r 1 ≤ r t at hcomb
      linarith only [hcomb]
    have hmon : r 0 ≤ r t :=
      sub_nonneg.mp ((mul_nonneg ht.1.le (sub_nonneg.mpr hlt.le)).trans hline)
    rw [slope_def_field, sub_zero, le_div_iff₀ ht.1]
    calc
      _ = t * (r 1 - r 0) * r 0 ^ (n - 1) := by ring
      _ ≤ (r t - r 0) * r 0 ^ (n - 1) :=
        mul_le_mul_of_nonneg_right hline (by positivity)
      _ ≤ r t ^ n - r 0 ^ n := power_secant hn hr.le hmon
      _ = _ := by rw [hp, hp]
  exact (not_lt_of_ge (hsec.trans hd₀)) (mul_pos (sub_pos.mpr hlt) (pow_pos hr _))

end Contact

/-- Root concavity of the translated overlap follows from ordinary
Brunn–Minkowski for nonempty compact convex sets. The key inclusion is
obtained by taking the same convex combination in K and in L. -/
theorem Bodies.overlap_concave_of_bm (P : Bodies n) (h₀ : 0 < volume.real (P.K ∩ P.L))
    (bm : ∀ K L : Set (Space n), IsCompact K → IsCompact L → Convex ℝ K → Convex ℝ L →
      K.Nonempty → L.Nonempty → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
        a * radius volume n K + b * radius volume n L ≤ radius volume n (a • K + b • L))
    (z : Space n) (h₁ : 0 < P.overlapAlong z 1) :
    ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun t => P.overlapAlong z t ^ ((n : ℝ)⁻¹)) := by
  let C (t : ℝ) := P.K ∩ shift (t • z) P.L
  have hcompact (t : ℝ) : IsCompact (C t) :=
    P.compactK.inter (P.compactL.image (continuous_const.add continuous_id))
  have hmix {s t a b : ℝ} {x y : Space n} (hx : x ∈ C s) (hy : y ∈ C t)
      (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
      a • x + b • y ∈ C (a * s + b * t) := by
    refine ⟨P.convexK hx.1 hy.1 ha hb hab, ?_⟩
    obtain ⟨x', hx', ex⟩ := hx.2
    obtain ⟨y', hy', ey⟩ := hy.2
    refine ⟨a • x' + b • y', P.convexL hx' hy' ha hb hab, ?_⟩
    change s • z + x' = x at ex
    change t • z + y' = y at ey
    change _ • z + (a • x' + b • y') = a • x + b • y
    rw [← ex, ← ey, add_smul, smul_add, smul_add, smul_smul, smul_smul]
    exact add_add_add_comm _ _ _ _
  have hconv (t : ℝ) : Convex ℝ (C t) := by
    intro x hx y hy a b ha hb hab
    have h := hmix hx hy ha hb hab
    rwa [← add_mul, hab, one_mul] at h
  have hzero : 0 < P.overlapAlong z 0 := by rwa [overlap_zero]
  obtain ⟨x, hx⟩ : (C 0).Nonempty := nonempty_of_measureReal_ne_zero hzero.ne'
  obtain ⟨y, hy⟩ : (C 1).Nonempty := nonempty_of_measureReal_ne_zero h₁.ne'
  have hne {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (C t).Nonempty := by
    have h := hmix hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    rw [mul_zero, mul_one, zero_add] at h
    exact ⟨_, h⟩
  refine ⟨convex_Icc _ _, ?_⟩
  intro s hs t ht a b ha hb hab
  have hsub : a • C s + b • C t ⊆ C (a * s + b * t) := by
    rintro _ ⟨_, ⟨x', hx', rfl⟩, _, ⟨y', hy', rfl⟩, rfl⟩
    exact hmix hx' hy' ha hb hab
  have hvol := measureReal_mono (μ := volume) hsub (hcompact _).measure_lt_top.ne
  exact (bm _ _ (hcompact s) (hcompact t) (hconv s) (hconv t) (hne hs) (hne ht) a b ha hb hab).trans
    (Real.rpow_le_rpow measureReal_nonneg hvol (by positivity))

/-- The forward implication in Proposition 1.8 uses only total balance,
the active support relation and the right derivative formula. -/
theorem balanced_contacts_of_maximum (P : Bodies n) (S : Measure X) [IsFiniteMeasure S]
    {u : X → Space n} (hu : Continuous u) {hC hK hL : X → ℝ}
    (hk : Continuous hK) (hl : Continuous hL)
    (hc : ∀ᵐ x ∂S, hC x = min (hK x) (hL x)) (hb : (∫ x, u x ∂S) = 0)
    (hd : ∀ z, HasDerivWithinAt (P.overlapAlong z) (contactSlope S u hK hL z) (Ioi 0) 0)
    (hmax : volume.real (P.K ∩ P.L) = P.M) : BalancedContacts S u hC hK hL := by
  apply (balanced_contacts_iff S hu hk hl hc hb).mpr
  intro z
  apply derivative_nonpos (hd z)
  intro t
  rw [overlap_zero, hmax]
  exact P.maximum.2 (mem_range_self (t • z))

/-- Proposition 1.8 from the stated variation and geometric hypotheses.
Root concavity is needed only in the reverse direction and only along
a segment with positive overlap at the far endpoint. -/
theorem maximum_position_iff_contacts (P : Bodies n) (hn : 0 < n)
    (h₀ : 0 < volume.real (P.K ∩ P.L)) (S : Measure X) [IsFiniteMeasure S]
    {u : X → Space n} (hu : Continuous u) {hC hK hL : X → ℝ}
    (hk : Continuous hK) (hl : Continuous hL)
    (hc : ∀ᵐ x ∂S, hC x = min (hK x) (hL x)) (hb : (∫ x, u x ∂S) = 0)
    (hd : ∀ z, HasDerivWithinAt (P.overlapAlong z) (contactSlope S u hK hL z) (Ioi 0) 0)
    (hconc : ∀ z, 0 < P.overlapAlong z 1 →
      ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun t => P.overlapAlong z t ^ ((n : ℝ)⁻¹))) :
    volume.real (P.K ∩ P.L) = P.M ↔ BalancedContacts S u hC hK hL := by
  refine ⟨balanced_contacts_of_maximum P S hu hk hl hc hb hd, ?_⟩
  intro h
  have hdir := (balanced_contacts_iff S hu hk hl hc hb).mp h
  obtain ⟨z, hz⟩ := P.maximum.1
  have h₁ : P.overlapAlong z 1 = P.M := by
    rw [Bodies.overlapAlong, one_smul]
    exact hz
  have hzero : 0 < P.overlapAlong z 0 := by rwa [overlap_zero]
  have he := endpoint_le_of_nonpos hn (f := P.overlapAlong z)
    (fun _ => measureReal_nonneg) hzero (hd z)
    (hdir z) (hconc z (P.posM.trans_eq h₁.symm))
  rw [h₁, overlap_zero] at he
  refine le_antisymm ?_ he
  rw [← overlap_zero P z]
  exact P.maximum.2 (mem_range_self ((0 : ℝ) • z))

end Dar
