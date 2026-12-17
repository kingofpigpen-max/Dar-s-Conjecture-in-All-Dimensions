module

public import Dar.MeanRelative
public import Dar.PowerGapComparison

@[expose] public section

/-!
# Geometric-mean inequalities imply the contact comparison

The coefficients a, b, d, s below are respectively the reciprocals
of P and Q, the contact coefficient, and the reciprocal of the volume
of the enlarged sum. Multiplication by the positive denominator T
gives the coefficients of the boundary inequality. The conclusion
is uniform in both the degree and the dimension of the space of forms.
-/

open MeasureTheory Set LinearMap
open scoped RealInnerProductSpace

namespace Dar.GeometricMean
open Competitor Perturbed

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X Y U : V →ₗ[ℝ] V} {H : V → ℝ} {k r n : ℕ} {w a b d s ε : ℝ}

/-- The two estimates for the form of the enlarged sum, together
with the order conditions for its two summands. -/
structure Estimates (w : ℝ) (k r : ℕ) (a b d s : ℝ)
    (X Y U : V →ₗ[ℝ] V) (H : V → ℝ) : Prop where
  contact : (b • Y - d • U).IsPositive
  summand : ∀ x, ⟪Y x,x⟫ ≤ H x
  lower : ∀ x, mean w (fun y => ⟪X y,y⟫) (fun y => ⟪Y y,y⟫) x ≤ c w^r * H x
  upper : ∀ x, s * H x ≤ c w^k * mean (1-w) (fun y => a*⟪X y,y⟫)
    (fun y => b*⟪Y y,y⟫ - d*⟪U y,y⟫) x

theorem Estimates.scale (he : Estimates w k r a b d s X Y U H) {t : ℝ} (ht : 0 ≤ t) :
    Estimates w k r (t*a) (t*b) (t*d) (t*s) X Y U H := by
  refine ⟨?_,he.summand,he.lower,?_⟩
  · rw [← smul_smul,← smul_smul,← smul_sub]
    exact he.contact.smul_of_nonneg ht
  intro x
  simp_rw [mul_assoc,← mul_sub]
  rw [homogeneous _ ht,mul_left_comm (c w ^ k)]
  exact mul_le_mul_of_nonneg_left (he.upper x) ht

variable [FiniteDimensional ℝ V]

private theorem relative_bounds
    (hw : 1/2 < w) (hw' : w < 1) (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hs : 0 < s)
    (hX : X.IsPositive) (hY : Y.IsPositive) (hU : U.IsPositive)
    (he : Estimates w k r a b d s X Y U H) :
    (∀ x, (b⁻¹)^w * PowerGap.relative hX (hY.smul_of_nonneg hb.le) w x ≤ c w^r * H x) ∧
    (∀ x, H x ≤ s⁻¹ * c w^k * a^w * PowerGap.relative hX he.contact (1-w) x) := by
  let A := b • Y
  let B := A - d • U
  have hA : A.IsPositive := hY.smul_of_nonneg hb.le
  have hB : B.IsPositive := he.contact
  have hA' (x : V) : ⟪A x,x⟫ = b * ⟪Y x,x⟫ := by
    rw [show A = b • Y from rfl,LinearMap.smul_apply,real_inner_smul_left]
  have hB' (x : V) : ⟪B x,x⟫ = b*⟪Y x,x⟫ - d*⟪U x,x⟫ := by
    rw [show B = A - d • U from rfl,LinearMap.sub_apply,inner_sub_left,hA',
      LinearMap.smul_apply,real_inner_smul_left]
  have hu (x) : s * H x ≤ c w^k *
      mean (1-w) (fun y => a*⟪X y,y⟫) (fun y => ⟪B y,y⟫) x := by
    simp_rw [hB']
    exact he.upper x
  have hk (x) (hx : ⟪X x,x⟫ = 0) : ⟪A x,x⟫ = 0 ∧ ⟪B x,x⟫ = 0 := by
    have hh := hu x
    have hf : Positive (fun y => a * ⟪X y,y⟫) :=
      ⟨fun _ => mul_nonneg ha.le (hX.inner_nonneg_left _),by simp⟩
    rw [mean_zero_left _ hf (positive_form hB) (by rw [hx,mul_zero]),mul_zero] at hh
    have hy := (he.summand x).trans (nonpos_of_mul_nonpos_right hh hs)
    have hy' := le_antisymm hy (hY.inner_nonneg_left x)
    constructor
    · rw [hA',hy',mul_zero]
    · refine le_antisymm ?_ (hB.inner_nonneg_left x)
      rw [hB',hy',mul_zero]
      exact sub_nonpos.mpr (mul_nonneg hd.le (hU.inner_nonneg_left x))
  constructor
  · intro x
    have h₁ := rescale hX hA (p := w) ⟨by linarith,hw'⟩ zero_le_one (inv_pos.mpr hb).le x
    rw [mean_relative hX hA ⟨by linarith,hw'⟩ (fun x hx => (hk x hx).1)] at h₁
    simp only [hA',inv_mul_cancel_left₀ hb.ne',Real.one_rpow,one_mul] at h₁
    exact h₁.symm.le.trans (he.lower x)
  · intro x
    have h₂ := rescale hX hB (p := 1-w) ⟨by linarith,by linarith⟩ ha.le zero_le_one x
    rw [mean_relative hX hB ⟨by linarith,by linarith⟩ (fun x hx => (hk x hx).2)] at h₂
    simp only [sub_sub_cancel,Real.one_rpow,one_mul,mul_one] at h₂
    rw [mul_assoc s⁻¹,mul_assoc s⁻¹,mul_assoc (c w ^ k),← h₂,le_inv_mul_iff₀ hs]
    exact hu x

variable {K₀ L₀ K L : ConvexBody (E n)}

/-- Conversion to the power inequalities with the same normalization
as in the boundary variational formula. -/
theorem comparison (hw : 1/2 < w) (hw' : w < 1) (hε : 0 ≤ ε)
    (hmin : Minimizer w ε K₀ L₀ K L) (hn : k+r+1 = n)
    (hX : X.IsPositive) (hY : Y.IsPositive) (hU : U.IsPositive)
    (he : Estimates w k r (prefactor w ε K L / volume.real (K : Set (E n)))
      (prefactor w ε K L / volume.real (L : Set (E n))) ((2*w-1)*(v K*v L)^w)
      (ratio w ε K₀ L₀ K L) X Y U H) (x : V) :
    ⟪U x,x⟫ ≤ factor w ε K₀ L₀ K L * ⟪X x,x⟫ := by
  have hn' : 0 < n := by omega
  have h := hmin.toNormalized
  have hpre := h.prefactor_pos hw hε
  have ha := div_pos hpre ((pow_pos (v_pos h.left) n).trans_eq (v_pow hn' _))
  have hb := div_pos hpre ((pow_pos (v_pos h.right) n).trans_eq (v_pow hn' _))
  have hd := mul_pos (by linarith : 0 < 2*w-1) (Real.rpow_pos_of_pos h.product_pos w)
  obtain ⟨hl,hu⟩ := relative_bounds hw hw' ha hb hd (hmin.ratio_pos hn') hX hY hU he
  refine PowerGap.comparison hX (hY.smul_of_nonneg hb.le) he.contact hU hw hw' hε hmin
    (k := k) (r := r) (H := H) ⟨hn,?_,?_,?_,?_⟩ x
  · intro y
    rw [LinearMap.sub_apply,inner_sub_left,LinearMap.smul_apply,LinearMap.smul_apply,
      real_inner_smul_left,real_inner_smul_left,sub_sub_cancel]
  · intro y
    rw [LinearMap.smul_apply,real_inner_smul_left,← inv_div,inv_mul_cancel_left₀ hb.ne']
    exact he.summand y
  · simpa only [inv_div] using hl
  · simpa only [inv_div] using hu

/-- The coefficients in the manuscript, before clearing the
denominator T. The first two arguments after the degrees are
the reciprocals of P and Q. -/
def Original (w ε : ℝ) (K₀ L₀ K L : ConvexBody (E n)) (k r : ℕ)
    (X Y U : V →ₗ[ℝ] V) (H : V → ℝ) : Prop :=
  let α := prefactor w ε K L / T w ε K₀ L₀ K L 1
  Estimates w k r (α / volume.real (K : Set (E n))) (α / volume.real (L : Set (E n)))
    ((2*w-1)*(v K*v L)^w / T w ε K₀ L₀ K L 1)
    (volume.real (Z ε (K+L) : Set (E n)))⁻¹ X Y U H

omit [FiniteDimensional ℝ V] in
theorem Original.clear (he : Original w ε K₀ L₀ K L k r X Y U H)
    (hmin : Minimizer w ε K₀ L₀ K L) :
    Estimates w k r (prefactor w ε K L / volume.real (K : Set (E n)))
      (prefactor w ε K L / volume.real (L : Set (E n))) ((2*w-1)*(v K*v L)^w)
      (ratio w ε K₀ L₀ K L) X Y U H := by
  unfold Original at he
  have ht := hmin.positive
  have h := he.scale ht.le
  simpa only [← mul_div_assoc,mul_div_cancel₀ _ ht.ne',← div_eq_mul_inv,ratio] using h

/-- The comparison in every degree, with a common threshold for all
minimizers and all dimensions of the space carrying the forms. -/
theorem eventual_comparison {P : Bodies n} {C₀ : ConvexBody (E n)} (hn : 2 ≤ n)
    (hw : 1/2 < w) (hw' : w < 1) (pos : Position P K₀ L₀ C₀)
    (hp : (model.data w).Minimizer w n P) (hb : 1 < b)
    (hb' : (model.data w).D n ^ (1/(2*w-1)) < b⁻¹) :
    ∃ t : ℝ, 0 < t ∧ ∀ ε ∈ Ioo (0:ℝ) t, ∀ K L : ConvexBody (E n), Minimizer w ε K₀ L₀ K L →
      ∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
        {X Y U : V →ₗ[ℝ] V} {H : V → ℝ} {k r : ℕ}, k+r+1 = n →
        X.IsPositive → Y.IsPositive → U.IsPositive →
        Original w ε K₀ L₀ K L k r X Y U H → ∀ x, b * ⟪U x,x⟫ ≤ ⟪X x,x⟫ := by
  obtain ⟨t,ht,hbound⟩ := factor_lt_inv hn hw hw' pos hp hb'
  refine ⟨t,ht,?_⟩
  intro ε hε K L hm V _ _ _ X Y U H k r hkr hX hY hU h x
  rw [← le_inv_mul_iff₀ (show 0 < b by linarith)]
  exact (comparison hw hw' hε.1.le hm hkr hX hY hU (h.clear hm) x).trans
    (mul_le_mul_of_nonneg_right (hbound ε hε K L hm).le (hX.inner_nonneg_left x))

end Dar.GeometricMean
