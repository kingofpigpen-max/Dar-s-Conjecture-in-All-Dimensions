module

public import Dar.CapTest
public import Dar.CapLimit

@[expose] public section

/-!
# Support estimates in the cutting direction

The two moments on the old boundary sum to the area vector of the
cutting section. Subtracting the linear function of a point in the
section gives a sharp upper bound for the first inherited support
integral. Applying Minkowski's first inequality to the complementary
cap also bounds the ratio of cap volume to section area.
-/

open MeasureTheory Set Filter Topology ConvexBody
open scoped RealInnerProductSpace

namespace Dar.Cut
open Competitor Dar.Dual

variable {n : ℕ} {K L C : ConvexBody (E n)} {P : Bodies n}
variable {μ ν : Measure (U n)} {u : U n} {p : Ioo (0 : ℝ) 1} {pos : Position P K L C}

/-- The area of the new face, measured on the upper cap. -/
noncomputable def faceMass (hC : (interior (C : Set (E n))).Nonempty)
    (u : U n) (p : Ioo (0 : ℝ) 1) :=
  (areaMeasure (n-1) (capBody hC u p)).real {-u}

private theorem test_int (σ : Measure (U n)) [IsFiniteMeasure σ] (X : ConvexBody (E n)) :
    Integrable (h X) σ :=
  (Convex.continuous_innerSupportFun_sphere X).integrable_of_hasCompactSupport
    (isClosed_tsupport _).isCompact

private theorem value_int (σ : Measure (U n)) [IsFiniteMeasure σ] :
    Integrable (fun v : U n => v.val) σ :=
  continuous_subtype_val.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact

private theorem support_split (W X : ConvexBody (E n)) (v : U n) :
    (∫ w, h X w ∂areaMeasure (n-1) W) =
      (∫ w, h X w ∂old W v) + (areaMeasure (n-1) W).real {v} * h X v := by
  have : IsFiniteMeasure (areaMeasure (n-1) W {v} • Measure.dirac v) :=
    Measure.smul_finite _ (measure_ne_top _ _)
  conv_lhs => rw [← old_add_new W v]
  rw [integral_add_measure (test_int _ _) (test_int _ _),integral_smul_measure,
    integral_dirac,smul_eq_mul]
  rfl

private theorem integral_self (hn : 0 < n) (W : ConvexBody (E n)) :
    (∫ v, h W v ∂areaMeasure (n-1) W) = (n:ℝ) * volume.real (W : Set (E n)) := by
  have he := mixedQuermassintegral_eq_inv_mul_integral_areaMeasure hn le_rfl W W
  rw [Nat.sub_self,mixedQuermassintegral_self,quermassintegralMixed_zero hn] at he
  rw [he,mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr hn.ne')]
  rfl

/-- The cone integral on the old boundary includes the contribution
of the cutting plane, with its sign reversed. -/
theorem old_support_integral (hn : 0 < n) (pos : Position P K L C) (u : U n)
    (p : Ioo (0 : ℝ) 1) :
    (∫ v, h C v ∂old (capBody ⟨0,pos.inside⟩ u p) (-u)) =
      (n:ℝ) * p.val + faceMass ⟨0,pos.inside⟩ u p * capHeight ⟨0,pos.inside⟩ u p := by
  have hC : (interior (C : Set (E n))).Nonempty := ⟨0,pos.inside⟩
  have he := integral_self hn (capBody hC u p)
  rw [support_split _ _ (-u),integral_congr_ae (old_cap hC u p).2.2.1,h_capBody_neg,
    volume_capBody,pos.unit,mul_one,mul_neg] at he
  unfold faceMass
  linarith only [he]

private theorem inherited_sum (hn : 0 < n) (hc : Contacts K L C μ ν)
    (u : U n) (p : Ioo (0 : ℝ) 1) :
    inherited ⟨0,hc.inside⟩ μ u p + inherited ⟨0,hc.inside⟩ ν u p =
      old (capBody ⟨0,hc.inside⟩ u p) (-u) := by
  have := hc.finite
  have := hc.symm.finite
  exact share_sum (split_area hn hc) (old_cap_le _ _ _)

/-- The inherited first moments sum to the area vector of the new face. -/
theorem complementary_moment (hn : 0 < n) (hc : Contacts K L C μ ν)
    (u : U n) (p : Ioo (0 : ℝ) 1) :
    V ⟨0,hc.inside⟩ ν u p =
      faceMass ⟨0,hc.inside⟩ u p • u.val - V ⟨0,hc.inside⟩ μ u p := by
  have := hc.finite
  have := hc.symm.finite
  have hC : (interior (C : Set (E n))).Nonempty := ⟨0,hc.inside⟩
  have hs := split_area hn hc
  have hν : ν ≤ areaMeasure (n-1) C := (Measure.le_add_left le_rfl).trans_eq hs.symm
  have := isFiniteMeasure_of_le ν (inherited_le hC u p hν)
  have : IsFiniteMeasure (face hC u p) := Measure.smul_finite _ (measure_ne_top _ _)
  have he := augmented_moment hC u p hs
  rw [augmented,integral_add_measure (value_int _) (value_int _),face,
    integral_smul_measure,integral_dirac,show (-u).val = -u.val from rfl,smul_neg] at he
  change V hC ν u p + -(faceMass hC u p • u.val) = -V hC μ u p at he
  rw [← sub_eq_add_neg] at he
  exact (sub_eq_iff_eq_add.mp he).trans (by rw [add_comm,sub_eq_add_neg])

private theorem support_moment (hn : 0 < n) (hc : Contacts K L C μ ν)
    (u : U n) (p : Ioo (0 : ℝ) 1) :
    K.innerSupportFun (V ⟨0,hc.inside⟩ μ u p) ≤
      ∫ v, h C v ∂inherited ⟨0,hc.inside⟩ μ u p := by
  have := hc.finite
  have hC : (interior (C : Set (E n))).Nonempty := ⟨0,hc.inside⟩
  have hμ : μ ≤ areaMeasure (n-1) C :=
    (Measure.le_add_right le_rfl).trans_eq (split_area hn hc).symm
  have hi := inherited_le hC u p hμ
  have := isFiniteMeasure_of_le μ hi
  apply innerSupportFun_le_iff.mpr
  intro x hx
  have ht : ∀ᵐ v ∂inherited hC μ u p, h C v = h K v :=
    (Measure.absolutelyContinuous_of_le hi).ae_le hc.left
  change ⟪x,(∫ v : U n, v.val ∂inherited hC μ u p)⟫ ≤ _
  rw [← integral_inner (value_int _),integral_congr_ae ht]
  exact integral_mono ((value_int _).const_inner x) (test_int _ _) fun v =>
    K.inner_le_innerSupportFun v.val hx

/-- The support bounds for a section point c and a lower bound r on
the support function of the original intersection. -/
structure CapSupportBounds (μ ν : Measure (U n)) (A : CutPiece pos u p)
    (r : ℝ) (c : E n) : Prop where
  mass_le : r * mass μ A ≤ ∫ v, h C v ∂inherited ⟨0,pos.inside⟩ μ u p
  left : K.innerSupportFun (V ⟨0,pos.inside⟩ μ u p) ≤
    ∫ v, h C v ∂inherited ⟨0,pos.inside⟩ μ u p
  upper : (∫ v, h C v ∂inherited ⟨0,pos.inside⟩ μ u p) ≤
    (n:ℝ) * p.val + ⟪c,V ⟨0,pos.inside⟩ μ u p⟫
  right : L.innerSupportFun (faceMass ⟨0,pos.inside⟩ u p • u.val - V ⟨0,pos.inside⟩ μ u p) ≤
    (n:ℝ) * p.val + faceMass ⟨0,pos.inside⟩ u p * capHeight ⟨0,pos.inside⟩ u p
  mem : faceMass ⟨0,pos.inside⟩ u p • u.val - V ⟨0,pos.inside⟩ μ u p ∈
    Submodule.span ℝ (Subtype.val '' ν.support)
  norm_le : ‖V ⟨0,pos.inside⟩ μ u p‖ ≤ mass μ A

theorem norm_V_le_mass (hn : 0 < n) (hc : Contacts K L C μ ν) (A : CutPiece pos u p) :
    ‖V ⟨0,pos.inside⟩ μ u p‖ ≤ mass μ A := by
  have := hc.finite
  have hC : (interior (C : Set (E n))).Nonempty := ⟨0,pos.inside⟩
  have hμ : μ ≤ areaMeasure (n-1) C :=
    (Measure.le_add_right le_rfl).trans_eq (split_area hn hc).symm
  have := isFiniteMeasure_of_le μ (inherited_le hC u p hμ)
  change ‖∫ v : U n, v.val ∂inherited hC μ u p‖ ≤ (inherited hC μ u p).real univ
  simpa only [one_mul] using norm_integral_le_of_norm_le_const (f := fun v : U n => v.val)
    (show ∀ᵐ v ∂inherited hC μ u p, ‖v.val‖ ≤ 1 from
      Eventually.of_forall fun v => (mem_sphere_zero_iff_norm.mp v.property).le)

/-- Both inherited measures satisfy the contact estimates, whether or
not either of them is balanced. -/
theorem cap_support_bounds (hn : 2 ≤ n) (hc : Contacts K L C μ ν)
    (A : CutPiece pos u p) {r : ℝ} {c : E n} (hr : ∀ v, r ≤ h C v)
    (hc₀ : c ∈ C) (hc₁ : ⟪c,u.val⟫ = capHeight ⟨0,pos.inside⟩ u p) :
    CapSupportBounds μ ν A r c := by
  have hn' : 0 < n := by omega
  have := hc.finite
  have := hc.symm.finite
  have hC : (interior (C : Set (E n))).Nonempty := ⟨0,pos.inside⟩
  have hs := split_area hn' hc
  have hμ : μ ≤ areaMeasure (n-1) C := (Measure.le_add_right le_rfl).trans_eq hs.symm
  have hν : ν ≤ areaMeasure (n-1) C := (Measure.le_add_left le_rfl).trans_eq hs.symm
  have := isFiniteMeasure_of_le μ (inherited_le hC u p hμ)
  have := isFiniteMeasure_of_le ν (inherited_le hC u p hν)
  have ht := old_support_integral hn' pos u p
  rw [← inherited_sum hn' hc,integral_add_measure (test_int _ _) (test_int _ _)] at ht
  have hv := complementary_moment hn' hc u p
  have hL := support_moment hn' hc.symm u p
  refine ⟨?_,support_moment hn' hc u p,?_,?_,?_,norm_V_le_mass hn' hc A⟩
  · have hi := integral_mono (integrable_const r) (test_int (inherited hC μ u p) C) hr
    rwa [integral_const,smul_eq_mul,mul_comm] at hi
  · have hm : c ∈ L := (pos.inter.subset hc₀).2
    have hl := (L.inner_le_innerSupportFun _ hm).trans hL
    rw [hv,inner_sub_right,real_inner_smul_right,hc₁] at hl
    linarith only [ht,hl]
  · have h₀ : 0 ≤ ∫ v, h C v ∂inherited hC μ u p := by
      refine integral_nonneg fun v => ?_
      have hh := C.inner_le_innerSupportFun v.val (interior_subset pos.inside)
      rwa [inner_zero_left] at hh
    rw [← hv]
    exact hL.trans ((le_add_of_nonneg_left h₀).trans_eq ht)
  · rw [← hv]
    exact V_mem hC u p hν

/-- On the lower cap, the support test of C differs from its self
test only at the new face. -/
private theorem lower_integral (hn : 0 < n) (pos : Position P K L C) (u : U n)
    (p : Ioo (0 : ℝ) 1) :
    (∫ v, h C v ∂areaMeasure (n-1) (capBody ⟨0,pos.inside⟩ (-u) (other p))) =
      (n:ℝ)*(1-p.val) + faceMass ⟨0,pos.inside⟩ u p * (h C u - capHeight ⟨0,pos.inside⟩ u p) := by
  have hC : (interior (C : Set (E n))).Nonempty := ⟨0,pos.inside⟩
  let D := capBody hC (-u) (other p)
  have hs := integral_self hn D
  have he : h D u = capHeight hC u p := by
    have ht := h_capBody_neg hC (-u) (other p)
    rwa [other,neg_neg,capHeight_neg,neg_neg] at ht
  have hm : (areaMeasure (n-1) D).real {u} = faceMass hC u p :=
    congrArg ENNReal.toReal (old_cap hC u p).2.2.2.1
  have hv : volume.real (D : Set (E n)) = 1 - p.val := by
    unfold D
    rw [volume_capBody,pos.unit,mul_one]
    rfl
  have hold : h D =ᵐ[old D u] h C := (old_cap hC u p).2.1
  rw [support_split _ _ u,he,hm,hv,integral_congr_ae hold] at hs
  rw [support_split _ _ u,hm]
  linarith only [hs]

/-- The elementary loss in Bernoulli's inequality gives a bound for
the fraction on the upper side of the cut. -/
private theorem depth_algebra (hn : 0 < n) {x p d : ℝ} (hp : 0 < p)
    (hx : 0 ≤ x) (he : x^n = 1-p) (h : (n:ℝ) * x^(n-1) ≤ (n:ℝ)*(1-p) + d) :
    (1-p) * p ≤ d := by
  have hx' : x ≤ 1 := by
    apply le_of_pow_le_pow_left₀ hn.ne' zero_le_one
    rw [he,one_pow]
    exact sub_le_self _ hp.le
  have h₁ : 1-p ≤ x^(n-1) := he.ge.trans (pow_le_pow_of_le_one hx hx' (Nat.sub_le _ _))
  have h₂ : p ≤ (n:ℝ)*(1-x) := by
    linarith only [he,one_add_mul_sub_le_pow (show -1 ≤ x by linarith) n]
  have h₃ : x^(n-1)*x = 1-p := by rw [← pow_succ,Nat.sub_add_cancel hn,he]
  refine (mul_le_mul_of_nonneg_right h₁ hp.le).trans
    ((mul_le_mul_of_nonneg_left h₂ (pow_nonneg hx _)).trans ?_)
  linarith only [h,congrArg (fun t : ℝ => (n:ℝ)*t) h₃]

/-- The cap volume is bounded by the product of area and depth,
divided by the complementary volume fraction. -/
theorem faceMass_depth (hn : 2 ≤ n) (pos : Position P K L C) (u : U n)
    (p : Ioo (0 : ℝ) 1) :
    (1-p.val) * p.val ≤ faceMass ⟨0,pos.inside⟩ u p *
      (h C u - capHeight ⟨0,pos.inside⟩ u p) := by
  have hn' : 0 < n := by omega
  have hC : (interior (C : Set (E n))).Nonempty := ⟨0,pos.inside⟩
  have hq := sub_pos.mpr p.property.2
  let D := capBody hC (-u) (other p)
  have hv : volume.real (D : Set (E n)) = 1 - p.val := by
    unfold D
    rw [volume_capBody,pos.unit,mul_one]
    rfl
  have hm := (first_comparison hn (interior_capBody hC (-u) (other p)) hC).1
  rw [size,pos.unit,Real.one_rpow,one_mul,pair,lower_integral hn' pos,
    le_inv_mul_iff₀ (show 0 < (n:ℝ) by positivity)] at hm
  refine depth_algebra hn' p.property.1 (x := size D) ?_ ?_ hm
  · exact Real.rpow_nonneg measureReal_nonneg _
  · rw [size,hv,Real.rpow_inv_natCast_pow hq.le hn'.ne']

theorem faceMass_pos (hn : 2 ≤ n) (pos : Position P K L C) (u : U n)
    (p : Ioo (0 : ℝ) 1) : 0 < faceMass ⟨0,pos.inside⟩ u p :=
  pos_of_mul_pos_left ((mul_pos (sub_pos.mpr p.property.2) p.property.1).trans_le
    (faceMass_depth hn pos u p)) (sub_nonneg.mpr (capHeight_bounds _ _ _).2.le)

/-- A vanishing volume fraction is of smaller order than its section area. -/
theorem tendsto_div_faceMass (hn : 2 ≤ n) (pos : Position P K L C)
    {v : ℕ → U n} {p : ℕ → Ioo (0 : ℝ) 1}
    (hu : Tendsto v atTop (𝓝 u)) (hp : Tendsto (fun i => (p i).val) atTop (𝓝 0)) :
    Tendsto (fun i => (p i).val / faceMass ⟨0,pos.inside⟩ (v i) (p i)) atTop (𝓝 0) := by
  have hC : (interior (C : Set (E n))).Nonempty := ⟨0,pos.inside⟩
  have hv : Tendsto (fun i => h C (v i)) atTop (𝓝 (h C u)) :=
    ((Convex.continuous_innerSupportFun_sphere C).tendsto u).comp hu
  have ht := (hv.sub (tendsto_capHeight_zero hC hu hp)).div
    (hp.const_sub 1) (by norm_num : (1:ℝ) - 0 ≠ 0)
  rw [sub_self,zero_div] at ht
  refine squeeze_zero (fun i => div_nonneg (p i).property.1.le (faceMass_pos hn pos _ _).le)
    (fun i => ?_) ht
  rw [Pi.div_apply,div_le_div_iff₀ (faceMass_pos hn pos _ _) (sub_pos.mpr (p i).property.2),
    mul_comm (p i).val]
  exact (faceMass_depth hn pos (v i) (p i)).trans_eq (mul_comm _ _)

end Dar.Cut
