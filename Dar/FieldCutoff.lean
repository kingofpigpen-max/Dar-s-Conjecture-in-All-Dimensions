module

public import Dar.FieldTransfer
public import Dar.SupportErosion
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Topology.TietzeExtension

@[expose] public section

/-!
# Smooth weights on a compact normal patch

Approximate a positive continuous weight from above on the smaller
patch and cut it off strictly inside the larger one. The energy loss
under any sufficiently small perturbation is multiplicative.
-/

open Set Metric ConvexBody TopologicalSpace Module MeasureTheory TauCeti Filter Topology
open scoped RealInnerProductSpace Pointwise ENNReal Manifold ContDiff
namespace Dar.Boundary.Smoothing
open Competitor Vanishing

variable {n k : ℕ} [NeZero n] [Fact (finrank ℝ (E n) = n-1+1)]
  {A : Opens (U n)} {J S R : Set (U n)} {f q g : U n → ℝ}
  {s : ℝ} {Y : ConvexBody (E n)} {B : ℝ}

omit [NeZero n] [Fact (finrank ℝ (E n) = n-1+1)] in
theorem smooth_cutoff (hf : Continuous f) (hS : IsCompact S)
    (hSJ : S ⊆ interior J) (hR : IsCompact R) (hJR : J ⊆ R)
    (hp : ∀ u ∈ R, 0 < f u) {c : ℝ} (hc : 1 < c) :
    ∃ (Q : E n → ℝ) (δ : ℝ), ContDiff ℝ ∞ Q ∧ 0 < δ ∧
      (∀ u : U n, 0 ≤ Q u.val) ∧ (∀ u : U n, u ∉ J → Q u.val = 0) ∧
      (∀ u ∈ S, f u ≤ Q u.val) ∧
      ∀ g : U n → ℝ, (∀ u, |g u-f u| < δ) → ∀ u ∈ R, δ ≤ g u ∧ Q u.val ≤ c * g u := by
  obtain ⟨a,ha,ha'⟩ := hR.exists_forall_le' hf.continuousOn hp
  have hc' : 0 < c-1 := sub_pos.mpr hc
  obtain ⟨δ,hδ,hδ'⟩ := exists_between (show 0 < min (a/2) ((c-1)*a/4) by positivity)
  rw [lt_min_iff] at hδ'
  obtain ⟨F,hF⟩ := ContinuousMap.exists_extension'
    (isClosed_sphere (x:=(0:E n)) (ε:=1)).isClosedEmbedding_subtypeVal (⟨f,hf⟩ : C(U n,ℝ))
  obtain ⟨P,hP,hp',-⟩ := F.continuous.exists_contDiff_approx ⊤
    (continuous_const (y:=δ/2)) (fun _ => half_pos hδ)
  have he (u : U n) : f u ≤ P u.val+δ/2 ∧ P u.val+δ/2 ≤ f u+δ := by
    have h := hp' u.val
    rw [show F u.val = f u from congrFun hF u,Real.dist_eq,abs_lt] at h
    constructor <;> linarith
  let V := (Subtype.val '' (interior J)ᶜ)ᶜ
  have ho : IsOpen V :=
    (isOpen_interior.isClosed_compl.isCompact.image continuous_subtype_val).isClosed.isOpen_compl
  have hs : Subtype.val '' S ⊆ V := by
    rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,hvu⟩
    exact hv ((Subtype.ext hvu : v = u).symm ▸ hSJ hu)
  obtain ⟨χ,hχ,hr,hsupp,hχ'⟩ := exists_contDiff_support_eq_eq_one_iff (n:=⊤) ho
    (hS.image continuous_subtype_val).isClosed hs
  let Q := fun x => χ x * (P x + δ/2)
  have hzero (u : U n) (hu : u ∉ J) : Q u.val = 0 := by
    have hv : χ u.val = 0 := not_ne_iff.mp fun h => (show u.val ∈ V from
      hsupp.subset h) ⟨u,mt (@interior_subset _ _ J u) hu,rfl⟩
    exact (congrArg (· * (P u.val+δ/2)) hv).trans (zero_mul _)
  refine ⟨Q,δ,hχ.mul (hP.add contDiff_const),hδ,?_,hzero,?_,?_⟩
  · intro u
    by_cases hu : u ∈ J
    · exact mul_nonneg (hr (mem_range_self u.val)).1 ((hp u (hJR hu)).le.trans (he u).1)
    · exact le_of_eq (hzero u hu).symm
  · intro u hu
    unfold Q
    rw [(hχ' _).mp (mem_image_of_mem _ hu),one_mul]
    exact (he u).1
  intro g hg u hu
  have hd := (abs_lt.mp (hg u)).1
  have h₁ : δ ≤ g u := by linarith [ha' u hu,hδ'.1]
  have h₂ : Q u.val ≤ f u + δ :=
    (mul_le_of_le_one_left ((hp u hu).le.trans (he u).1)
      (hr (mem_range_self u.val)).2).trans (he u).2
  have hga : a/2 ≤ g u := by linarith [ha' u hu,hδ'.1]
  exact ⟨h₁,by linarith [mul_le_mul_of_nonneg_left hga hc'.le,hδ'.2]⟩

theorem minimum_monotone (hn : 2 ≤ n) (hs : 0 < s)
    (hi : (interior (↑(Y+s • unitBall n) : Set (E n))).Nonempty)
    (hk : 1 ≤ k) (φ : Module.Dual ℝ (singularGroup k A))
    (hS : IsCompact S) (hSA : S ⊆ A)
    (hf : Continuous f) (hg : Continuous g) (hp : ∀ u ∈ S, 0 ≤ f u)
    (he : ∀ u ∈ S, f u ≤ g u) :
    minimum (Y+s • unitBall n) Y f S hk φ ≤ minimum (Y+s • unitBall n) Y g S hk φ :=
  iInf_mono fun η => ENNReal.ofReal_le_ofReal
    (action_weight_mono hn hs hi (hf.pow _) (hg.pow _) A.isOpen hS hSA
      (fun u hu => pow_le_pow_left₀ (hp u hu) (he u hu) _) (normalVector_continuous η.val))

theorem action_dominated (hn : 2 ≤ n) (hs : 0 < s)
    (hi : (interior (↑(Y+s • unitBall n) : Set (E n))).Nonempty)
    (hq : Continuous q) (hg : Continuous g) (hR : IsCompact R) (hRA : R ⊆ A)
    {c : ℝ} (he : ∀ u ∈ R, q u ≤ c * g u) (η : closedForms (𝓡 (n-1)) A k) :
    action (Y+s • unitBall n) Y q R (normalVector η) ≤
      c * action (Y+s • unitBall n) Y g R (normalVector η) := by
  refine (action_weight_mono hn hs hi hq (continuous_const.mul hg) A.isOpen hR hRA
    he (normalVector_continuous η)).trans_eq ?_
  unfold action
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun z => mul_assoc c (g z.1) _

theorem Weight.localize (a : Weight A J q) (hJR : J ⊆ R)
    (K Y : ConvexBody (E n)) (η : closedForms (𝓡 (n-1)) A k) :
    action K Y q univ (normalVector η) = action K Y q R (normalVector η) := by
  rw [action,preimage_univ,setIntegral_univ,action]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
    rw [show q z.1 = 0 from a.zero (fun hu => hz (hJR hu)),zero_mul]).symm

end Dar.Boundary.Smoothing
