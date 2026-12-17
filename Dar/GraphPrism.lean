module

public import Dar.ConeLift
public import Dar.BoundaryShift
public import Mathlib.Tactic.Module

@[expose] public section

/-!
# Flattening a radial cone into a prism

The radial parameter is raised to the ambient dimension so the
Jacobian is constant along every ray. Uniqueness of boundary normals
suffices for the computation, including for sections of parallel bodies.
-/

open Set ConvexBody Filter Topology MeasureTheory
open scoped RealInnerProductSpace Pointwise NNReal ENNReal
namespace Dar.Boundary.Chart
open Competitor

variable {n : ℕ} {K Y : ConvexBody (E n)} {a x : E n} {u : U n} {s : ℝ}

def Regular (K : ConvexBody (E n)) : Prop :=
  ∀ ⦃x : E n⦄ ⦃u v : U n⦄, (u,x) ∈ bundle K → (v,x) ∈ bundle K → u = v

theorem regular_parallel (Y : ConvexBody (E n)) (hs : 0 < s) :
    Regular (Y+s • unitBall n) :=
  fun _ _ _ hx hy => parallel_normal_unique hs hx hy

theorem Regular.translate (h : Regular K) (z : E n) : Regular (z +ᵥ K) := by
  intro x u v hu hv
  apply h (x := x-z)
  · rw [mem_bundle_iff,← normal_shift_iff K z,add_sub_cancel,← mem_bundle_iff]
    exact hu
  · rw [mem_bundle_iff,← normal_shift_iff K z,add_sub_cancel,← mem_bundle_iff]
    exact hv

variable [NeZero n]

theorem Regular.normal_eq (h : Regular K) (hi : (interior (K : Set (E n))).Nonempty)
    (hx : (u,x) ∈ bundle K) : normal K x = u :=
  h (mem_bundle_iff.mpr (normal_spec hi (mem_bundle_iff.mp hx).mem_frontier)) hx

theorem Regular.continuous_normal (h : Regular K) (hi : (interior (K : Set (E n))).Nonempty) :
    ContinuousOn (normal K) (frontier (K : Set (E n))) := by
  rw [continuousOn_iff_continuous_domRestrict,continuous_iff_isClosed]
  intro A ha
  let T := bundle K ∩ Prod.fst ⁻¹' A
  have hc : IsClosed (Prod.snd '' T) :=
    isClosedMap_snd_of_compactSpace _ ((bundle_closed K).inter (ha.preimage continuous_fst))
  have he : (frontier (K : Set (E n))).domRestrict (normal K) ⁻¹' A =
      Subtype.val ⁻¹' (Prod.snd '' T) := by
    ext p
    constructor
    · intro hp
      exact ⟨(normal K p.val,p.val),⟨mem_bundle_iff.mpr (normal_spec hi p.property),hp⟩,rfl⟩
    · rintro ⟨⟨u,x⟩,⟨hx,hu⟩,he⟩
      change x = p.val at he
      subst x
      change normal K p.val ∈ A
      rw [h.normal_eq hi hx]
      exact hu
  rw [he]
  exact hc.preimage continuous_subtype_val

theorem Regular.covector (h : Regular K) (hi : (0 : E n) ∈ interior (K : Set (E n)))
    (ha : a ≠ 0) : ContinuousAt (coneCovector K) a := by
  have hf : ContinuousAt (fun b => (normal K (radial K b)).val) a := by
    have ht : Tendsto (radial K) (𝓝 a) (𝓝[frontier (K : Set (E n))] radial K a) :=
      tendsto_nhdsWithin_iff.mpr ⟨radial_continuousAt hi ha,
        (eventually_ne_nhds ha).mono fun _ hb => radial_mem_frontier hi hb⟩
    exact continuous_subtype_val.continuousAt.tendsto.comp
      ((h.continuous_normal ⟨0,hi⟩ _ (radial_mem_frontier hi ha)).tendsto.comp ht)
  exact ((hf.inner (𝕜 := ℝ) (radial_continuousAt hi ha)).inv₀
    (normal_inner_pos hi (radial_mem_frontier hi ha)).ne').smul
      ((innerSL ℝ).continuous.continuousAt.comp hf)

theorem Regular.deriv_gauge (h : Regular K) (hi : (0 : E n) ∈ interior (K : Set (E n)))
    (ha : a ≠ 0) : HasFDerivAt (gauge (K : Set (E n))) (coneCovector K a) a := by
  refine hasFDerivAt_iff_isLittleO.mpr (Asymptotics.IsLittleO.of_bound ?_)
  intro ε hε
  filter_upwards [eventually_ne_nhds ha,(h.covector hi ha).tendsto.eventually
    (Metric.ball_mem_nhds _ hε)] with b hb hd
  rw [dist_eq_norm] at hd
  rw [Real.norm_of_nonneg (sub_nonneg.mpr (coneCovector_le hi ha hb))]
  have hb' := coneCovector_le hi hb ha
  rw [←neg_sub b a,map_neg] at hb'
  refine le_trans ?_ (((coneCovector K b-coneCovector K a).le_opNorm (b-a)).trans
    (mul_le_mul_of_nonneg_right hd.le (norm_nonneg _)))
  rw [_root_.sub_apply]
  apply le_trans _ (Real.le_norm_self _)
  linarith only [hb']

noncomputable def prismMap (K : ConvexBody (E n)) (e a : E n) : E n :=
  radial K a + (gauge (K : Set (E n)) a ^ n) • e

theorem Regular.prism_deriv (h : Regular K) (hi : (0 : E n) ∈ interior (K : Set (E n)))
    (ha : a ≠ 0) (e : E n) :
    HasFDerivAt (prismMap K e) ((gauge (K : Set (E n)) a)⁻¹ •
      (ContinuousLinearMap.id ℝ (E n) + (coneCovector K a).smulRight
        (((n:ℝ)*gauge (K : Set (E n)) a ^ n) • e - radial K a))) a := by
  let r := gauge (K : Set (E n)) a
  have hr : 0 < r := radial_gauge_pos hi ha
  have hg := h.deriv_gauge hi ha
  have hd : DifferentiableAt ℝ (radial K) a := (hg.differentiableAt.inv hr.ne').smul differentiableAt_id
  have hI : HasFDerivAt id
      (r • fderiv ℝ (radial K) a + (coneCovector K a).smulRight (radial K a)) a := by
    apply (hg.fun_smul hd.hasFDerivAt).congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds ha] with b hb
    exact (gauge_radial hi hb).symm
  have he := hI.unique (hasFDerivAt_id _)
  convert hd.hasFDerivAt.fun_add ((hg.pow n).smul_const e) using 1
  · rfl
  ext v : 1
  have hv := DFunLike.congr_fun he v
  change r • fderiv ℝ (radial K) a v + coneCovector K a v • radial K a = v at hv
  change r⁻¹ • (v + coneCovector K a v • (((n:ℝ)*r^n) • e - radial K a)) =
    fderiv ℝ (radial K) a v + ((n • r^(n-1)) * coneCovector K a v) • e
  apply smul_right_injective (E n) hr.ne'
  dsimp only
  rw [smul_inv_smul₀ hr.ne',smul_sub,smul_add r,smul_smul r,nsmul_eq_mul,
    show r*((n:ℝ)*r^(n-1)*coneCovector K a v) = (n:ℝ)*r^n*coneCovector K a v by
      rw [← mul_assoc,← mul_assoc,mul_comm r (n:ℝ),mul_assoc (n:ℝ),← pow_succ',
        Nat.sub_add_cancel (NeZero.one_le : 1 ≤ n)]]
  nth_rw 1 [← hv]
  module

theorem Regular.prism_det (h : Regular K) (hi : (0 : E n) ∈ interior (K : Set (E n)))
    (ha : a ≠ 0) (e : E n) :
    (fderiv ℝ (prismMap K e) a).det = (n : ℝ) * coneCovector K a e := by
  rw [(h.prism_deriv hi ha e).fderiv]
  change LinearMap.det ((gauge (K : Set (E n)) a)⁻¹ •
    (ContinuousLinearMap.id ℝ (E n) + (coneCovector K a).smulRight
      (((n:ℝ)*gauge (K : Set (E n)) a ^ n) • e - radial K a)).toLinearMap) = _
  rw [LinearMap.det_smul,finrank_euclideanSpace_fin,det_rank_one_update,
    map_sub,map_smul,coneCovector_radial hi ha,smul_eq_mul,inv_pow]
  have hp := radial_gauge_pos hi ha
  field_simp
  ring

end Dar.Boundary.Chart
