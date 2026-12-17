module

public import Dar.CapLimits
public import Dar.Configuration

@[expose] public section

/-!
# A test on a small cap before changing coordinates

Add a body H to the first piece. Suppose the projection of H to
the contact span has radius at most b. Both the support test and
the possible displacement of the maximizing translate then cost
at most b times the mass of the inherited first measure. This
estimate does not require convergence of transported area measures.
-/

open MeasureTheory Set ConvexBody
open scoped Pointwise RealInnerProductSpace

namespace Dar.Cut
open Competitor Dar.Dual

variable {n : ℕ} {K L C H : ConvexBody (E n)} {P : Bodies n} {w : ℝ}
variable {μ ν : Measure (U n)} {u : U n} {p : Ioo (0 : ℝ) 1}
variable {pos : Position P K L C} {S : Submodule ℝ (E n)} {b ε D : ℝ}

noncomputable def mass (μ : Measure (U n)) (_A : CutPiece pos u p) :=
  (inherited ⟨0,pos.inside⟩ μ u p).real univ

/-- Two costs of enlarging a cap, measured on the support
of the inherited first measure. -/
private theorem two_costs (σ : Measure (U n)) [IsFiniteMeasure σ]
    (hs : ∀ᵐ v ∂σ, v.val ∈ S) (hH : ∀ x ∈ H, ‖S.starProjection x‖ ≤ b) :
    pair σ H ≤ σ.real univ * b / (n:ℝ) ∧
      ∀ x ∈ H, -⟪(∫ v : U n, v.val ∂σ),x⟫ ≤ σ.real univ * b := by
  have hi : Integrable (fun v : U n => v.val) σ :=
    continuous_subtype_val.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  have h (x : E n) (hx : x ∈ H) (v : U n) (hv : v.val ∈ S) : |⟪x,v.val⟫| ≤ b := by
    have he := S.starProjection_inner_eq_zero x _ hv
    rw [inner_sub_left,sub_eq_zero] at he
    rw [he]
    exact (abs_real_inner_le_norm _ _).trans (by rw [mem_sphere_zero_iff_norm.mp v.property,mul_one]; exact hH x hx)
  have hb : (∫ _ : U n, b ∂σ) = σ.real univ * b := by rw [integral_const,smul_eq_mul]
  constructor
  · have ih : Integrable (Competitor.h H) σ :=
      (Convex.continuous_innerSupportFun_sphere H).integrable_of_hasCompactSupport
        (isClosed_tsupport _).isCompact
    rw [pair,← hb,div_eq_inv_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply integral_mono_ae ih (integrable_const _)
    filter_upwards [hs] with v hv
    exact innerSupportFun_le_iff.mpr (fun x hx => (le_abs_self _).trans (h x hx v hv))
  intro x hx
  rw [real_inner_comm,← integral_inner hi,← integral_neg,← hb]
  apply integral_mono_ae (hi.const_inner x).neg (integrable_const _)
  filter_upwards [hs] with v hv
  exact (neg_le_abs _).trans (h x hx v hv)

/-- The unfavorable sign of the missing translation estimate is the
hypothesis used in the contradiction argument of Lemma A.1. -/
def SmallError (μ : Measure (U n)) (A : CutPiece pos u p)
    (B : CutPiece pos (-u) (other p)) (ε : ℝ) : Prop :=
  ∀ x ∈ A.X, ∀ y ∈ A.Y,
    -⟪V ⟨0,pos.inside⟩ μ u p,x-y-B.z⟫ ≤ ε * p.val

private theorem translate_bound (A : CutPiece pos u p) (B : CutPiece pos (-u) (other p))
    (hδ : 0 ≤ capError μ A B) (he : SmallError μ A B ε)
    (hb : ∀ a ∈ H, -⟪V ⟨0,pos.inside⟩ μ u p,a⟫ ≤ mass μ A * b)
    {z : E n} (hi : ((↑(A.X+H) : Set (E n)) ∩ (z +ᵥ (A.Y : Set (E n)))).Nonempty) :
    -⟪V ⟨0,pos.inside⟩ μ u p,z-A.z⟫ ≤ ε * p.val + mass μ A * b := by
  obtain ⟨q,hq,hy⟩ := hi
  rw [coe_add] at hq
  obtain ⟨x,hx,a,ha,rfl⟩ := hq
  obtain ⟨y,hy,hy'⟩ := hy
  change z+y = x+a at hy'
  have hz : z-A.z = (x-y-B.z) + a - (A.z-B.z) := by
    rw [show z = x+a-y from eq_sub_of_add_eq hy']
    abel
  rw [hz,inner_sub_right,inner_add_right]
  unfold capError at hδ
  linarith only [he x hx y hy,hb a ha,hδ]

private theorem radius_cap (hn : 0 < n) {Z : ConvexBody (E n)} :
    size Z * size (capBody ⟨0,pos.inside⟩ u p) ^ (n-1) =
      p.val * (volume.real (Z : Set (E n)) / p.val) ^ (n:ℝ)⁻¹ := by
  have h := p.property.1
  unfold size
  erw [volume_capBody,pos.unit,mul_one,Real.div_rpow measureReal_nonneg h.le,
    ← mul_div_assoc,eq_div_iff (Real.rpow_pos_of_pos h _).ne',mul_assoc,← pow_succ,
    Nat.sub_add_cancel hn,Real.rpow_inv_natCast_pow h.le hn.ne',mul_comm]

private theorem control (hn : 0 < n) {p s M a z q : ℝ} (hp : 0 < p)
    (hq : q ≤ D*p) (hb : 0 ≤ b) (ha : a ≤ q*b / (n:ℝ))
    (hz : z ≤ ε*p + q*b) (hm : p*M ≤ s + a + z / (n:ℝ)) :
    M ≤ s / p + (ε + 2*b*D) / (n:ℝ) := by
  have h : 0 < (n:ℝ) := by positivity
  have ha' := (le_div_iff₀ h).mp ha
  have hm' := (le_div_iff₀ h).mp (sub_le_iff_le_add'.mpr hm)
  field_simp
  nlinarith only [hm',ha',hz,mul_le_mul_of_nonneg_right hq hb]

theorem cap_test (hn : 2 ≤ n) (hw : 1/2 < w) (hw' : w < 1)
    (hp : (model.data w).Minimizer w n P) (hc : Contacts K L C μ ν)
    (hs : ∀ v ∈ μ.support, v.val ∈ S)
    (A : CutPiece pos u p) (B : CutPiece pos (-u) (other p))
    (he : SmallError μ A B ε) (hq : mass μ A ≤ D*p.val)
    (hb : 0 ≤ b) (hH : ∀ x ∈ H, ‖S.starProjection x‖ ≤ b)
    (z : E n) (hi : (interior ((↑(A.X+H) : Set (E n)) ∩ (z +ᵥ (A.Y : Set (E n))))).Nonempty) :
    (volume.real ((↑(A.X+H) : Set (E n)) ∩ (z +ᵥ (A.Y : Set (E n)))) / p.val) ^ (n:ℝ)⁻¹ ≤
      capSupport μ ν A / p.val + (ε + 2*b*D) / (n:ℝ) := by
  have hn' : 0 < n := by omega
  have := hc.finite
  have := hc.symm.finite
  have hC : (interior (C : Set (E n))).Nonempty := ⟨0,pos.inside⟩
  have hs' := split_area hn' hc
  have hμ := inherited_le hC u p (show μ ≤ areaMeasure (n-1) C from
    (Measure.le_add_right le_rfl).trans_eq hs'.symm)
  have := isFiniteMeasure_of_le μ hμ
  have hsp := cap_split hC u p hs'
  have : IsFiniteMeasure (augmented hC ν u p) :=
    isFiniteMeasure_of_le (areaMeasure (n-1) (capBody hC u p))
      ((Measure.le_add_left le_rfl).trans_eq hsp.symm)
  have hS : ∀ᵐ v ∂inherited hC μ u p, v.val ∈ S := by
    filter_upwards [(Measure.absolutelyContinuous_of_le hμ).ae_le
      (Measure.support_mem_ae (μ := μ))] with v hv
    exact hs v hv
  obtain ⟨h₁,h₂⟩ := two_costs _ hS hH
  have h₃ := translate_bound A B (capError_nonneg hn hw hw' hp hc hc.symm A B) he
    (b := b) (H := H) h₂ (hi.mono interior_subset)
  let Z : ConvexBody (E n) := ⟨(↑(A.X+H) : Set (E n)) ∩ (z +ᵥ (A.Y : Set (E n))),
    (A.X+H).convex.inter (A.Y.convex.vadd z),
    (A.X+H).isCompact.inter_right (A.Y.isCompact.vadd z).isClosed,hi.mono interior_subset⟩
  have h₄ := (first_comparison hn (interior_capBody hC u p)
    (show (interior (Z : Set (E n))).Nonempty from hi)).1
  rw [hsp,Dual.pair_add,radius_cap (pos := pos) hn'] at h₄
  have hx := (pair_of_subset hn' (inherited hC μ u p)
    (show (Z : Set (E n)) ⊆ (↑(A.X+H) : Set (E n)) from inter_subset_left)).1
  have hy := (pair_of_subset hn' (augmented hC ν u p)
    (show (Z : Set (E n)) ⊆ (↑(z +ᵥ A.Y) : Set (E n)) from inter_subset_right)).1
  refine control hn' p.property.1 hq hb h₁ h₃ ((h₄.trans (add_le_add hx hy)).trans_eq ?_)
  rw [pair_sum,translated_pair,augmented_moment hC u p hs',capSupport_eq hn' hc hc.symm,
    expense,inner_neg_left,inner_sub_right]
  ring

end Dar.Cut
