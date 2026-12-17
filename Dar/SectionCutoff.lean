module

public import Dar.SectionRow
public import Dar.MixedLocalized

/-!
# Localizing normalized potentials

On every fixed compact set the normalized potentials eventually have Lipschitz
first derivatives. Multiplication by a smooth bump gives a globally admissible
test for the mixed derivative estimate.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped RealInnerProductSpace Pointwise NNReal ENNReal ContDiff

namespace Dar.Sections

open MixedDerivative

variable {X ι : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] {D : Set X} {f : X → ℝ} {G : X → X} {E : Submodule ℝ X}
  {l : Filter ι} {h : ι → ℝ} {L : ι → X ≃L[ℝ] X} {α C : ℝ}

namespace Cutoff

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

omit [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] in
private theorem times_lip {K : Set X} (hk : IsCompact K)
    {F : X → ℝ} {g : X → Y} {A B : ℝ≥0}
    (hf : LipschitzOnWith A F K) (hg : LipschitzOnWith B g K) :
    ∃ T : ℝ≥0, LipschitzOnWith T (fun x => F x • g x) K := by
  obtain ⟨a,ha⟩ := hk.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨b,hb⟩ := hk.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨a.toNNReal * B + A * b.toNNReal,?_⟩
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [dist_eq_norm,← sub_add_sub_cancel _ (F x • g y),← smul_sub,← sub_smul]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul]
  refine (add_le_add
    (mul_le_mul ((ha x hx).trans (Real.le_coe_toNNReal _)) (hg.norm_sub_le hx hy)
      (norm_nonneg _) (by positivity))
    (mul_le_mul (hf.norm_sub_le hx hy) ((hb y hy).trans (Real.le_coe_toNNReal _))
      (norm_nonneg _) (by positivity))).trans ?_
  simp only [NNReal.coe_add,NNReal.coe_mul,dist_eq_norm]
  exact le_of_eq (by ring)

omit [NormedSpace ℝ Y] in
private theorem global_lip {r R : ℝ} {g : X → Y} {M : ℝ≥0}
    (hr : r < R) (hg : LipschitzOnWith M g (closedBall 0 R))
    (hz : ∀ x, r < dist x 0 → g x = 0) :
    ∃ T : ℝ≥0, LipschitzWith T g := by
  obtain ⟨a,ha⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hg.continuousOn
  let T := max M (a / (R-r)).toNNReal
  have he (x y : X) (hx : x ∈ closedBall (0:X) R) (hy : y ∉ closedBall (0:X) R) :
      dist (g x) (g y) ≤ (T:ℝ) * dist x y := by
    have hy' := lt_of_not_ge (mt mem_closedBall.mpr hy)
    rw [hz y (hr.trans hy'),dist_zero_right]
    by_cases h : r < dist x 0
    · rw [hz x h,norm_zero]; positivity
    have hxy : R - r ≤ dist x y := by
      have := dist_triangle y x 0
      rw [dist_comm y x] at this
      linarith
    have ht : a / (R - r) ≤ (T:ℝ) :=
      (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.mpr (le_max_right _ _))
    exact (ha x hx).trans (((div_le_iff₀ (sub_pos.mpr hr)).mp ht).trans
      (mul_le_mul_of_nonneg_left hxy (by positivity)))
  refine ⟨T,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  by_cases hx : x ∈ closedBall (0:X) R
  · by_cases hy : y ∈ closedBall (0:X) R
    · exact (hg.dist_le_mul _ hx _ hy).trans
        (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (le_max_left _ _)) dist_nonneg)
    exact he _ _ hx hy
  by_cases hy : y ∈ closedBall (0:X) R
  · rw [dist_comm,dist_comm x]; exact he _ _ hy hx
  rw [hz x (hr.trans (lt_of_not_ge (mt mem_closedBall.mpr hx))),
    hz y (hr.trans (lt_of_not_ge (mt mem_closedBall.mpr hy))),dist_self]
  positivity

variable (χ : ContDiffBump (0:X))

theorem vanishes (f : X → ℝ) {x : X} (hx : χ.rOut < dist x 0) :
    (χ : X → ℝ) * f =ᶠ[𝓝 x] 0 := by
  filter_upwards [(isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds hx]
    with y hy
  change χ.rOut < dist y 0 at hy
  simp [χ.zero_of_le_dist (le_of_lt hy)]

theorem localized (f : X → ℝ) {R : ℝ} (hR : χ.rOut < R)
    (hf : ∀ x ∈ closedBall (0:X) R, DifferentiableAt ℝ f x)
    {A : ℝ≥0} (hl : LipschitzOnWith A (fderiv ℝ f) (closedBall 0 R)) :
    Localized ((χ : X → ℝ) * f) := by
  have hc := isCompact_closedBall (0:X) R
  have hv := convex_closedBall (0:X) R
  obtain ⟨a,ha⟩ := hc.exists_bound_of_continuousOn hl.continuousOn
  have hF := hv.lipschitzOnWith_of_nnNorm_fderiv_le hf (C := a.toNNReal)
    (fun x hx => NNReal.coe_le_coe.mp ((ha x hx).trans (Real.le_coe_toNNReal _)))
  have hχ : ContDiff ℝ (1:ℕ) (χ : X → ℝ) := χ.contDiff
  have hχ' : ContDiff ℝ (1:ℕ) (fderiv ℝ (χ : X → ℝ)) :=
    (χ.contDiff (n := 2)).fderiv_right (by norm_num)
  obtain ⟨_,h₁⟩ := hχ.contDiffOn.exists_lipschitzOnWith (by simp) hv hc
  obtain ⟨_,h₂⟩ := hχ'.contDiffOn.exists_lipschitzOnWith (by simp) hv hc
  obtain ⟨_,hg⟩ := times_lip hc h₁ hF
  refine ⟨χ.hasCompactSupport.mul_right,?_,global_lip hR hg
    (fun x hx => (vanishes χ f hx).self_of_nhds),?_⟩
  · intro x
    by_cases hx : x ∈ closedBall (0:X) R
    · exact (hχ.differentiable (by simp) x).mul (hf x hx)
    exact (differentiableAt_const (0:ℝ)).congr_of_eventuallyEq
      (vanishes χ f (hR.trans (lt_of_not_ge (mt mem_closedBall.mpr hx))))
  obtain ⟨m,hm⟩ := times_lip hc h₁ hl
  obtain ⟨p,hp⟩ := times_lip hc hF h₂
  apply global_lip (M := m+p) hR
  · intro x hx y hy
    rw [fderiv_mul (hχ.differentiable (by simp) x) (hf x hx),
      fderiv_mul (hχ.differentiable (by simp) y) (hf y hy)]
    exact hm.add hp hx hy
  intro x hx
  rw [(vanishes χ f hx).fderiv_eq]
  simp

omit [FiniteDimensional ℝ X] in
theorem partial_congr {g : X → ℝ} {x : X} (he : f =ᶠ[𝓝 x] g) (v w : X) :
    partial₂ f v w x = partial₂ g v w x := by
  have h' : MixedDerivative.slope f w =ᶠ[𝓝 x] MixedDerivative.slope g w := by
    filter_upwards [he.fderiv (𝕜 := ℝ)] with y hy
    rw [MixedDerivative.slope,MixedDerivative.slope,hy]
  exact h'.lineDeriv_eq

theorem inside (f : X → ℝ) {x : X} (hx : dist x 0 < χ.rIn) (v w : X) :
    partial₂ ((χ : X → ℝ) * f) v w x = partial₂ f v w x := by
  apply partial_congr
  filter_upwards [isOpen_ball.mem_nhds (mem_ball.mpr hx)] with y hy
  simp [χ.one_of_mem_closedBall (ball_subset_closedBall hy)]

theorem outside (f : X → ℝ) {x : X} (hx : χ.rOut < dist x 0) (v w : X) :
    partial₂ ((χ : X → ℝ) * f) v w x = 0 := by
  rw [partial_congr (vanishes χ f hx)]
  simp [partial₂,MixedDerivative.slope,lineDeriv]

end Cutoff

namespace Scale
variable (s : Scale l E D f G h L α C)
include s

theorem localized (χ : ContDiffBump (0:X)) :
    ∀ᶠ i in l, Localized ((χ : X → ℝ) * potential f h L i) := by
  have hk := isCompact_closedBall (0:X) (χ.rOut+1)
  filter_upwards [s.first hk,s.deriv_lip hk] with i hi hi'
  obtain ⟨_,hl⟩ := hi'
  exact Cutoff.localized χ _ (lt_add_one _)
    (fun x hx => (hi x hx).self_of_nhds.1) hl

theorem mixed_mem [MeasurableSpace X] [BorelSpace X] (v w : X) {K : Set X}
    (hk : IsCompact K) : ∀ᶠ i in l, MemLp (partial₂ (potential f h L i) w v)
      (3/2) (volume.restrict K) := by
  obtain ⟨R,hR,hr⟩ := hk.isBounded.subset_closedBall_lt 0 0
  let χ : ContDiffBump (0:X) := ⟨R+1,R+2,by positivity,by linarith⟩
  filter_upwards [s.localized χ] with i hi
  apply ((hi.mem w v (3/2)).restrict K).ae_eq
  filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
  exact Cutoff.inside χ _ ((mem_closedBall.mp (hr hx)).trans_lt (lt_add_one _)) w v

end Scale

variable [MeasurableSpace X] [BorelSpace X]

theorem partial_mean {u : X → ℝ} (hu : Localized u) (v w : X) :
    ∫ x, partial₂ u v w x = 0 := by
  obtain ⟨_,hl⟩ := hu.first_lip w
  have hc : HasCompactSupport (MixedDerivative.slope u w) :=
    (hu.compact.fderiv ℝ).comp_left (g := fun T : X →L[ℝ] ℝ => T w) rfl
  simpa [partial₂,lineDeriv] using ((LipschitzWith.const (1:ℝ)).integral_lineDeriv_mul_eq
    (μ := volume) hl hc (-v)).symm

end Dar.Sections
