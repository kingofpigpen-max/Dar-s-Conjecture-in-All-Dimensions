module

public import Dar.LocalComparison
public import Dar.ActionCompact

@[expose] public section

/-!
# A variational estimate from mixed tests

The test is chosen before the competitor, and the competitor may
depend on the test. Take as test an approximate minimizer and vary
it a small distance towards the competitor. The uniform bound enters
only in the quadratic remainder.
-/

open Set ConvexBody TopologicalSpace Module MeasureTheory TauCeti Filter Topology
open scoped RealInnerProductSpace Pointwise ENNReal Manifold
namespace Dar.Boundary.Smoothing
open Competitor Vanishing

theorem quadratic_infimum {X : Type*} [Nonempty X] {Q : X → ℝ} {R : X → X → ℝ} {B C : ℝ}
    (hB : 0 ≤ B) (hp : ∀ x, 0 ≤ Q x)
    (hc : ∀ x y, ∀ a ∈ Ioo (0:ℝ) 1, ∃ z,
      Q z ≤ (1-a)^2*Q x + 2*a*(1-a)*R y x + a^2*Q y)
    (ht : ∀ x, ∀ ε : ℝ, 0 < ε → ∃ y, Q y ≤ C ∧ R y x ≤ Real.sqrt (B*Q x) + ε) :
    (⨅ x, Q x) ≤ B := by
  have hbd : BddBelow (range Q) := ⟨0,forall_mem_range.mpr hp⟩
  let d := ⨅ x, Q x
  have h (a : ℝ) (ha : a ∈ Ioo (0:ℝ) 1) : d ≤ B + a*(3+C) := by
    obtain ⟨ha,ha'⟩ := ha
    obtain ⟨x,hx⟩ := exists_lt_of_ciInf_lt (f:=Q) (show d < d+a^2 from
      lt_add_of_pos_right d (sq_pos_of_pos ha))
    obtain ⟨y,hy,hr⟩ := ht x a ha
    obtain ⟨z,hz⟩ := hc x y a ⟨ha,ha'⟩
    have hs : 2*R y x ≤ B+Q x+2*a := by
      have hs : Real.sqrt (B*Q x) ≤ (B+Q x)/2 := by
        have := hp x
        apply Real.sqrt_le_iff.mpr
        exact ⟨by positivity,by nlinarith [sq_nonneg (B-Q x)]⟩
      linarith
    have hl : d ≤ Q z := ciInf_le hbd z
    apply le_of_mul_le_mul_left _ ha
    nlinarith only [hl,hz,mul_le_mul_of_nonneg_left hs
      (mul_nonneg ha.le (sub_nonneg.mpr ha'.le)),
      mul_le_mul_of_nonneg_left hx.le (sub_nonneg.mpr ha'.le),
      mul_le_mul_of_nonneg_left hy (sq_nonneg a),
      mul_nonneg (sq_nonneg a) hB, pow_pos ha 3]
  have hh : Tendsto (fun a : ℝ => B+a*(3+C)) (𝓝[>] 0) (𝓝 B) := by
    simpa using (show Continuous (fun a : ℝ => B+a*(3+C)) by fun_prop).continuousWithinAt
      (s := Ioi 0) (x := 0) |>.tendsto
  apply ge_of_tendsto hh
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from zero_lt_one)] with a ha
  exact h a ha

variable {n k : ℕ} [NeZero n] [Fact (finrank ℝ (E n) = n-1+1)]
  {H Y : ConvexBody (E n)} {A : Opens (U n)} {s : ℝ}
  {T J : Set (U n)} {q f χ : U n → ℝ}

omit [NeZero n] in
theorem normalVector_mix (ξ η : closedForms (𝓡 (n-1)) A k) (a b : ℝ) (u : U n) :
    normalVector (a • ξ + b • η) u = a • normalVector ξ u + b • normalVector η u := by
  by_cases h : Nonempty A
  · simp only [normalVector,dite_eq_left h,pull,Submodule.coe_add,
      Submodule.coe_smul_of_tower,mpullback_add,mpullback_smul,Pi.add_apply,Pi.smul_apply]
    exact (map_add (alternatingFormEquiv (E n) k).symm _ _).trans (congrArg₂ (· + ·)
      (map_smul (alternatingFormEquiv (E n) k).symm a _)
      (map_smul (alternatingFormEquiv (E n) k).symm b _))
  · simp [normalVector,h]

noncomputable def mixed (Y : ConvexBody (E n)) (q : U n → ℝ)
    (η ξ : closedForms (𝓡 (n-1)) A k) (z : U n × E n) :=
  q z.1 * ⟪curvature Y k z.2 (normalVector η z.1),normalVector ξ z.1⟫

theorem mixed_integrable (hn : 2 ≤ n) (hs : 0 < s) (he : H = Y+s • unitBall n)
    (hi : (interior (H : Set (E n))).Nonempty) (hq : Continuous q)
    (hJ : IsCompact J) (hJA : J ⊆ A) (h₀ : EqOn q 0 Jᶜ)
    (η ξ : closedForms (𝓡 (n-1)) A k) :
    Integrable (mixed Y q η ξ) (joint H) := by
  obtain ⟨v,hv,ev⟩ := extend_blade hJ A.isOpen hJA (normalVector_continuous η)
  obtain ⟨w,hw,ew⟩ := extend_blade hJ A.isOpen hJA (normalVector_continuous ξ)
  let G := fun z : U n × (E n →L[ℝ] E n) =>
    q z.1 * ⟪(exteriorPower.map k z.2.toLinearMap).toContinuousLinearMap (v z.1),w z.1⟫
  have hG : Continuous G := (hq.comp continuous_fst).mul
    ((((continuous_exteriorPower (V:=E n) k).comp continuous_snd).clm_apply
      (hv.comp continuous_fst)).inner (hw.comp continuous_fst))
  have ee : mixed Y q η ξ = fun z => G (z.1,shape Y z.2) := by
    funext z
    unfold mixed G
    by_cases hj : z.1 ∈ J
    · simp only [ev hj,ew hj]; rfl
    · simp only [show q z.1 = 0 from h₀ hj,zero_mul]
  have hm : Measurable (fun z : U n × E n => G (z.1,shape Y z.2)) :=
    hG.measurable.comp (measurable_fst.prodMk ((measurable_shape Y).comp measurable_snd))
  rw [ee,joint,integrable_map_measure hm.aestronglyMeasurable (ae_pair hn hi)]
  exact integrable_shape_test hn hi hs he hG

private theorem mixed_identity {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {A : V →L[ℝ] V} (ha : A.IsPositive) (x y : V) (q a : ℝ) :
    q * ⟪A ((1-a) • x + a • y),((1-a) • x + a • y)⟫ =
      (1-a)^2*(q*⟪A x,x⟫) + 2*a*(1-a)*(q*⟪A y,x⟫) + a^2*(q*⟪A y,y⟫) := by
  have hh := ha.inner_left_eq_inner_right x y
  rw [real_inner_comm _ x] at hh
  simp only [map_add,map_smul,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,hh]
  ring

set_option maxHeartbeats 600000 in
theorem action_mix (hn : 2 ≤ n) (hs : 0 < s) (he : H = Y+s • unitBall n)
    (hi : (interior (H : Set (E n))).Nonempty) (hq : Continuous q)
    (hJ : IsCompact J) (hJA : J ⊆ A) (h₀ : EqOn q 0 Jᶜ)
    (ξ η : closedForms (𝓡 (n-1)) A k) (a : ℝ) :
    action H Y q univ (normalVector ((1-a) • ξ + a • η)) =
      (1-a)^2 * action H Y q univ (normalVector ξ) +
        2*a*(1-a)*(∫ z, mixed Y q η ξ z ∂joint H) + a^2 * action H Y q univ (normalVector η) := by
  subst H
  have hm := mixed_integrable (k:=k) hn hs rfl hi hq hJ hJA h₀
  have h₁ := (hm ξ ξ).const_mul ((1-a)^2)
  have h₂ := (hm η ξ).const_mul (2*a*(1-a))
  have h₃ := (hm η η).const_mul (a^2)
  have ed (ψ : closedForms (𝓡 (n-1)) A k) :
      action (Y+s • unitBall n) Y q univ (normalVector ψ) =
      ∫ z, mixed Y q ψ ψ z ∂joint (Y+s • unitBall n) := by
    rw [action,preimage_univ,setIntegral_univ]; rfl
  simp only [ed]
  rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,← integral_add h₁ h₂]
  refine Eq.trans ?_ (integral_add (h₁.add h₂) h₃)
  apply integral_congr_ae
  filter_upwards [curvature_positive_ae_joint hn hs hi k] with z hz
  simp only [mixed,normalVector_mix]
  exact mixed_identity hz (normalVector ξ z.1) (normalVector η z.1) (q z.1) a

end Dar.Boundary.Smoothing
