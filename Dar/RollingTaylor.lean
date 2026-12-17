module

public import Dar.RollingShape

@[expose] public section

/-!
# Two-sided quadratic tests for the boundary

At a point where the Gauss map is differentiable, quadratic arcs with
a given tangential velocity enter or leave the parallel body according
to the sign of the second derivative of the distance. The proof needs
only differentiability of the normal at the initial point.
-/

open Set ConvexBody Filter Topology
open scoped RealInnerProductSpace Pointwise NNReal
namespace Dar.Boundary
open Competitor

variable {n : ℕ} {Y : ConvexBody (E n)} {x v : E n} {u : U n} {s c δ : ℝ}

private theorem strict_min_test {g g' : ℝ → ℝ} {d : ℝ} (hg : Continuous g)
    (h₁ : ∀ᶠ τ in 𝓝 (0 : ℝ), HasDerivAt g (g' τ) τ)
    (h₀ : g' 0 = 0) (h₂ : HasDerivAt g' d 0) (hd : 0 < d) :
    ∀ᶠ τ in 𝓝[≠] (0 : ℝ), g 0 < g τ := by
  have hs := (hasDerivAt_iff_tendsto_slope.mp h₂).eventually (lt_mem_nhds hd)
  obtain ⟨⟨a,b⟩,⟨ha,hb⟩,h⟩ := (nhds_basis_Ioo (0 : ℝ)).mem_iff.mp
    (h₁.and (eventually_nhdsWithin_iff.mp hs))
  have h' (t : ℝ) (ht : t ∈ Ioo a b) (ht' : t ≠ 0) : 0 < g' t / t := by
    have h' : 0 < slope g' 0 t := (h ht).2 ht'
    rwa [slope_def_field,h₀,sub_zero,sub_zero] at h'
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds ha hb),
    self_mem_nhdsWithin] with t ht ht'
  change t ∈ Ioo a b at ht
  change t ≠ 0 at ht'
  rcases lt_or_gt_of_ne ht' with ht₀ | ht₀
  · have hi : Ioo t 0 ⊆ Ioo a b := Ioo_subset_Ioo ht.1.le hb.le
    obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope g g' ht₀ hg.continuousOn
      (fun _ hz => (h (hi hz)).1)
    have hz' : g' z < 0 := by
      simpa using (lt_div_iff_of_neg hz.2).mp (h' z (hi hz) hz.2.ne)
    rw [he] at hz'
    have hgt := (div_lt_iff₀ (sub_pos.mpr ht₀)).mp hz'
    simpa using hgt
  · have hi : Ioo 0 t ⊆ Ioo a b := Ioo_subset_Ioo ha.le ht.2.le
    obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope g g' ht₀ hg.continuousOn
      (fun _ hz => (h (hi hz)).1)
    have hz' : 0 < g' z := by
      simpa using (lt_div_iff₀ hz.1).mp (h' z (hi hz) hz.1.ne')
    rw [he] at hz'
    simpa using (lt_div_iff₀ (sub_pos.mpr ht₀)).mp hz'

/-- Quadratic displacement with tangent velocity v and inward acceleration c. -/
noncomputable def testArc (x v : E n) (u : U n) (c τ : ℝ) : E n :=
  x + τ • v - (τ^2 / 2 * c) • u.val

@[simp] theorem testArc_zero (x v : E n) (u : U n) (c : ℝ) : testArc x v u c 0 = x := by
  simp [testArc]

theorem hasDerivAt_testArc (x v : E n) (u : U n) (c τ : ℝ) :
    HasDerivAt (testArc x v u c) (v - (τ*c) • u.val) τ := by
  have h : HasDerivAt (fun t : ℝ => t^2 / 2 * c) (τ*c) τ := by
    convert (((hasDerivAt_id' τ).pow 2).div_const 2).mul_const c using 1
    norm_num
  unfold testArc
  simpa only [one_smul] using
    (((hasDerivAt_id' τ).smul_const v).const_add x).fun_sub (h.smul_const u.val)

private theorem arc_distance (hs : 0 < s) (hx : (u,x) ∈ bundle (Y+s • unitBall n))
    (hd : DifferentiableAt ℝ (gauss Y) x) (hv : ⟪u.val,v⟫ = 0) (c : ℝ) :
    ∃ g' : ℝ → ℝ, (∀ᶠ τ in 𝓝 (0 : ℝ), HasDerivAt (coreDist Y ∘ testArc x v u c) (g' τ) τ) ∧
      g' 0 = 0 ∧ HasDerivAt g' (⟪shape Y x v,v⟫ - c) 0 := by
  let g' := fun t : ℝ => ⟪gauss Y (testArc x v u c t),v - (t*c) • u.val⟫
  refine ⟨g',?_,?_,?_⟩
  · have h₀ : 0 < coreDist Y (testArc x v u c 0) := by
      rw [testArc_zero,coreDist_eq hs.le hx]; exact hs
    have h := (coreDist_continuous Y).continuousAt.comp
      (hasDerivAt_testArc x v u c 0).continuousAt
    filter_upwards [h.eventually_const_lt h₀] with τ hτ
    exact (coreDist_hasGradientAt hτ).hasFDerivAt.comp_hasDerivAt τ
      (hasDerivAt_testArc x v u c τ)
  · simp only [g',testArc_zero,gauss_eq hs hx,zero_mul,zero_smul,sub_zero,hv]
  · have h₁ : HasDerivAt (gauss Y ∘ testArc x v u c) (shape Y x v) 0 := by
      have h : HasFDerivAt (gauss Y) (shape Y x) (testArc x v u c 0) := by
        rw [testArc_zero]; exact hd.hasFDerivAt
      simpa using h.comp_hasDerivAt 0 (hasDerivAt_testArc x v u c 0)
    have h₂ := (hasDerivAt_const (0 : ℝ) v).fun_sub
      (((hasDerivAt_id' (0 : ℝ)).mul_const c).smul_const u.val)
    have he := HasDerivAt.inner ℝ h₁ h₂
    simp only [Function.comp_apply,testArc_zero,gauss_eq hs hx,zero_mul,one_mul,
      zero_smul,sub_zero,zero_sub,inner_neg_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,mem_sphere_zero_iff_norm.mp u.property,one_pow,
      mul_one] at he
    convert he using 1
    ring

theorem testArc_out (hs : 0 < s) (hx : (u,x) ∈ bundle (Y+s • unitBall n))
    (hd : DifferentiableAt ℝ (gauss Y) x) (hv : ⟪u.val,v⟫ = 0)
    (hc : c < ⟪shape Y x v,v⟫) :
    ∀ᶠ τ in 𝓝[≠] (0 : ℝ), testArc x v u c τ ∉ Y+s • unitBall n := by
  obtain ⟨g',h₁,h₀,h₂⟩ := arc_distance hs hx hd hv c
  have h : Continuous (coreDist Y ∘ testArc x v u c) :=
    (coreDist_continuous Y).comp (continuous_iff_continuousAt.mpr
      fun τ => (hasDerivAt_testArc x v u c τ).continuousAt)
  filter_upwards [strict_min_test h h₁ h₀ h₂ (sub_pos.mpr hc)] with τ hτ
  rw [Function.comp_apply,testArc_zero,coreDist_eq hs.le hx] at hτ
  exact fun hm => hτ.not_ge ((mem_parallel_iff hs.le).mp hm)

theorem testArc_in (hs : 0 < s) (hx : (u,x) ∈ bundle (Y+s • unitBall n))
    (hd : DifferentiableAt ℝ (gauss Y) x) (hv : ⟪u.val,v⟫ = 0)
    (hc : ⟪shape Y x v,v⟫ < c) :
    ∀ᶠ τ in 𝓝 (0 : ℝ), testArc x v u c τ ∈ Y+s • unitBall n := by
  obtain ⟨g',h₁,h₀,h₂⟩ := arc_distance hs hx hd hv c
  have h : Continuous (coreDist Y ∘ testArc x v u c) :=
    (coreDist_continuous Y).comp (continuous_iff_continuousAt.mpr
      fun τ => (hasDerivAt_testArc x v u c τ).continuousAt)
  have h' := strict_min_test h.neg (g' := -g') (h₁.mono fun _ hτ => hτ.neg)
    (by simp [h₀]) h₂.neg (neg_pos.mpr (sub_neg.mpr hc))
  filter_upwards [eventually_nhdsWithin_iff.mp h'] with τ hτ
  rcases eq_or_ne τ 0 with rfl | hne
  · rw [testArc_zero]; exact hx.1
  · have hh := hτ hne
    simp only [Pi.neg_apply,Function.comp_apply,testArc_zero,coreDist_eq hs.le hx,neg_lt_neg_iff] at hh
    exact (mem_parallel_iff hs.le).mpr hh.le


theorem testArc_mem (hs : 0 < s) (hx : (u,x) ∈ bundle (Y+s • unitBall n))
    (hd : DifferentiableAt ℝ (gauss Y) x) (hv : ⟪u.val,v⟫ = 0) (hδ : 0 < δ) :
    ∀ᶠ τ in 𝓝 (0 : ℝ), testArc x v u (⟪shape Y x v,v⟫ + δ) τ ∈ Y+s • unitBall n :=
  testArc_in hs hx hd hv (lt_add_of_pos_right _ hδ)

theorem testArc_notMem (hs : 0 < s) (hx : (u,x) ∈ bundle (Y+s • unitBall n))
    (hd : DifferentiableAt ℝ (gauss Y) x) (hv : ⟪u.val,v⟫ = 0) (hδ : 0 < δ) :
    ∀ᶠ τ in 𝓝[≠] (0 : ℝ), testArc x v u (⟪shape Y x v,v⟫ - δ) τ ∉ Y+s • unitBall n :=
  testArc_out hs hx hd hv (sub_lt_self _ hδ)

/-- A quadratic test lying inside for all small displacements bounds the
normal curvature from above. -/
theorem shape_le_of_testArc (hs : 0 < s) (hx : (u,x) ∈ bundle (Y+s • unitBall n))
    (hd : DifferentiableAt ℝ (gauss Y) x) (hv : ⟪u.val,v⟫ = 0)
    (hm : ∀ᶠ τ in 𝓝 (0 : ℝ), testArc x v u c τ ∈ Y+s • unitBall n) :
    ⟪shape Y x v,v⟫ ≤ c := by
  by_contra! h
  obtain ⟨_,ho,hi⟩ := ((testArc_out hs hx hd hv h).and
    (hm.filter_mono nhdsWithin_le_nhds)).exists
  exact ho hi

end Dar.Boundary
