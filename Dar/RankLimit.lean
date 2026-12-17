module

public import Dar.CapLimit

@[expose] public section

/-!
# Loss of rank in the limit of shrinking caps

A common ball in the transformed caps bounds the inverse maps after
projection onto the subspace of cutting directions. The widths of the
original caps in these directions tend to zero. Thus a limiting unit
normal annihilates the range of the limiting operator.
-/

open Metric Filter Set ConvexBody
open scoped Topology Pointwise RealInnerProductSpace

namespace Dar
open Competitor

variable {n : ℕ}

/-- Differences remove the translation and transfer both estimates on the
original cap to the ball. -/
private theorem rank_ball_bounds {S : Submodule ℝ (E n)} {X : ConvexBody (E n)}
    {hX : (interior (X : Set (E n))).Nonempty} {u : U n} {p : Ioo (0 : ℝ) 1}
    {e : E n ≃L[ℝ] E n} {a : E n} {r : ℝ} (hu : u.val ∈ S) (hr : 0 < r)
    (hb : ball 0 r ⊆ (↑(a +ᵥ (capBody hX u p).map e.toContinuousLinearMap) : Set (E n)))
    {x : E n} (hx : x ∈ ball 0 r) :
    ‖(S.starProjection.comp e.symm.toContinuousLinearMap) x‖ ≤ diam (X : Set (E n)) ∧
      ⟪(S.starProjection.comp e.symm.toContinuousLinearMap) x,u.val⟫ ≤
        h X u - capHeight hX u p := by
  rw [coe_vadd,coe_map] at hb
  obtain ⟨_,⟨v,hv,rfl⟩,h1⟩ := hb hx
  obtain ⟨_,⟨w,hw,rfl⟩,h0⟩ := hb (mem_ball_self hr)
  change a + e v = x at h1
  change a + e w = 0 at h0
  have he : e.symm x = v - w := by
    apply e.injective
    rw [e.apply_symm_apply,map_sub]
    calc x = (a + e v) - (a + e w) := by rw [h1,h0,sub_zero]
         _ = _ := add_sub_add_left_eq_sub _ _ _
  change ‖S.starProjection (e.symm x)‖ ≤ _ ∧ ⟪S.starProjection (e.symm x),u.val⟫ ≤ _
  rw [he]
  constructor
  · apply (S.norm_starProjection_apply_le _).trans
    rw [← dist_eq_norm]
    exact dist_le_diam_of_mem X.isCompact.isBounded hv.1 hw.1
  · have he' := S.starProjection_inner_eq_zero (v-w) _ hu
    rw [inner_sub_left,sub_eq_zero] at he'
    rw [← he',inner_sub_left]
    exact sub_le_sub (X.inner_le_innerSupportFun _ hv.1) hw.2

/-- The projected inverse maps have a subsequential limit with range
strictly contained in the original space of directions. -/
theorem rank_limit_subspace (S : Submodule ℝ (E n)) (X : ConvexBody (E n))
    (hX : (interior (X : Set (E n))).Nonempty) (u : ℕ → U n) (p : ℕ → Ioo (0 : ℝ) 1)
    (hu : ∀ i, (u i).val ∈ S) (hp : Tendsto (fun i => (p i).val) atTop (𝓝 0))
    (e : ℕ → E n ≃L[ℝ] E n) (a : ℕ → E n) {r : ℝ} (hr : 0 < r)
    (hball : ∀ᶠ i in atTop, ball 0 r ⊆
      (↑(a i +ᵥ (capBody hX (u i) (p i)).map (e i).toContinuousLinearMap) : Set (E n))) :
    ∃ (φ : ℕ → ℕ) (J : E n →L[ℝ] E n), StrictMono φ ∧
      Tendsto (fun i => S.starProjection.comp (e (φ i)).symm.toContinuousLinearMap)
        atTop (𝓝 J) ∧ LinearMap.range J.toLinearMap < S := by
  let A (i : ℕ) := S.starProjection.comp (e i).symm.toContinuousLinearMap
  let d := diam (X : Set (E n)) / (r/2)
  have hhalf := half_pos hr
  have hbound : ∀ᶠ i in atTop, (A i,u i) ∈
      Metric.closedBall (0 : E n →L[ℝ] E n) d ×ˢ (univ : Set (U n)) := by
    filter_upwards [hball] with i hi
    refine ⟨mem_closedBall_zero_iff.mpr ?_,mem_univ _⟩
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (div_nonneg diam_nonneg hhalf.le)
    intro x hx
    have hm : (r/2) • x ∈ ball (0 : E n) r := by
      rw [mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg hhalf.le,hx,mul_one]
      exact half_lt_self hr
    have hb := (rank_ball_bounds (hu i) hr hi hm).1
    rw [map_smul,norm_smul,Real.norm_of_nonneg hhalf.le,mul_comm] at hb
    exact (le_div_iff₀ hhalf).mpr hb
  obtain ⟨⟨J,v⟩,_,φ,hφ,hlim⟩ :=
    ((isCompact_closedBall _ _).prod isCompact_univ).tendsto_subseq' hbound.frequently
  rw [nhds_prod_eq] at hlim
  have hJ : Tendsto (A ∘ φ) atTop (𝓝 J) := hlim.fst
  have hv : Tendsto (u ∘ φ) atTop (𝓝 v) := hlim.snd
  have hv' := (continuous_subtype_val.tendsto v).comp hv
  have hJx (x : E n) : Tendsto (fun i => A (φ i) x) atTop (𝓝 (J x)) := by
    have hcont : Continuous (fun T : E n →L[ℝ] E n => T x) := by fun_prop
    exact (hcont.tendsto J).comp hJ
  refine ⟨φ,J,hφ,hJ,lt_of_le_not_ge ?_ ?_⟩
  · rintro _ ⟨x,rfl⟩
    exact S.isClosed_of_finiteDimensional.mem_of_tendsto (hJx x)
      (Eventually.of_forall fun _ => S.starProjection_apply_mem _)
  · have hvS : v.val ∈ S := S.isClosed_of_finiteDimensional.mem_of_tendsto hv'
      (Eventually.of_forall fun i => hu (φ i))
    have hsup : Tendsto (fun i => h X (u (φ i))) atTop (𝓝 (h X v)) :=
      ((Convex.continuous_innerSupportFun_sphere X).tendsto v).comp hv
    have hdiff := hsup.sub (tendsto_capHeight_zero hX hv (p := p ∘ φ)
      (hp.comp hφ.tendsto_atTop))
    rw [sub_self] at hdiff
    have hle (x : E n) (hx : x ∈ ball 0 r) : ⟪J x,v.val⟫ ≤ 0 := by
      apply le_of_tendsto_of_tendsto ((hJx x).inner hv') hdiff
      filter_upwards [hφ.tendsto_atTop.eventually hball] with i hi
      exact (rank_ball_bounds (hu (φ i)) hr hi hx).2
    intro hfull
    obtain ⟨x,hx⟩ := hfull hvS
    change J x = v.val at hx
    have hc : ContinuousAt (fun t : ℝ => t • x) 0 := by fun_prop
    have hm : ∀ᶠ t in 𝓝 (0:ℝ), t • x ∈ ball (0:E n) r :=
      hc.eventually (isOpen_ball.mem_nhds (by simp [hr]))
    have ht : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    obtain ⟨t,ht',htx⟩ := (ht.and (hm.filter_mono nhdsWithin_le_nhds)).exists
    have hbad := hle _ htx
    rw [map_smul,hx,real_inner_smul_left,real_inner_self_eq_norm_sq,
      mem_sphere_zero_iff_norm.mp v.property,one_pow,mul_one] at hbad
    exact ht'.not_ge hbad

/-- In particular, the rank drops along the chosen subsequence. -/
theorem rank_limit (S : Submodule ℝ (E n)) (X : ConvexBody (E n))
    (hX : (interior (X : Set (E n))).Nonempty) (u : ℕ → U n) (p : ℕ → Ioo (0 : ℝ) 1)
    (hu : ∀ i, (u i).val ∈ S) (hp : Tendsto (fun i => (p i).val) atTop (𝓝 0))
    (e : ℕ → E n ≃L[ℝ] E n) (a : ℕ → E n) {r : ℝ} (hr : 0 < r)
    (hball : ∀ᶠ i in atTop, ball 0 r ⊆
      (↑(a i +ᵥ (capBody hX (u i) (p i)).map (e i).toContinuousLinearMap) : Set (E n))) :
    ∃ (φ : ℕ → ℕ) (J : E n →L[ℝ] E n), StrictMono φ ∧
      Tendsto (fun i => S.starProjection.comp (e (φ i)).symm.toContinuousLinearMap)
        atTop (𝓝 J) ∧
        Module.finrank ℝ (LinearMap.range J.toLinearMap) < Module.finrank ℝ S := by
  obtain ⟨φ,J,hφ,hJ,hlt⟩ := rank_limit_subspace S X hX u p hu hp e a hr hball
  exact ⟨φ,J,hφ,hJ,Submodule.finrank_lt_finrank_of_lt hlt⟩

end Dar
