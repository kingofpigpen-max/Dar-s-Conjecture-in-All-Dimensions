module

public import Dar.SectionQuadratic

/-!
# Bounds for the blocks of the localized Hessian

The product rule contributes a bounded error on the support of the cutoff.
Positivity controls a general entry by the corresponding diagonal entries,
and gives a quadratic estimate if one of the directions is horizontal.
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

variable (χ : ContDiffBump (0:X))

def region := closedBall (0:X) χ.rOut

theorem compact : IsCompact (region χ) := isCompact_closedBall _ _

theorem subset (E : Submodule ℝ X) (hr : χ.rOut < α/8) :
    region χ ⊆ strip E α := by
  intro x hx
  have hx' := mem_closedBall.mp hx
  rw [dist_zero_right] at hx'
  exact ((Eᗮ.norm_orthogonalProjectionOnto_apply_le x).trans hx').trans_lt hr

theorem cutoff_bound :
    ∃ b : ℝ, 0 < b ∧ ∀ x ∈ region χ, ∀ v w : X, ‖v‖ = 1 → ‖w‖ = 1 →
      |fderiv ℝ (χ : X → ℝ) x v| ≤ b ∧
      |fderiv ℝ (fderiv ℝ (χ : X → ℝ)) x v w| ≤ b := by
  have h' := (χ.contDiff (n := 2)).fderiv_right (m := 1) (by norm_num)
  obtain ⟨a,ha⟩ := (compact χ).exists_bound_of_continuousOn h'.continuous.continuousOn
  obtain ⟨b,hb⟩ := (compact χ).exists_bound_of_continuousOn
    (h'.fderiv_right (m := 0) (by norm_num)).continuous.continuousOn
  refine ⟨max 1 (max a b),by positivity,?_⟩
  intro x hx v w hv hw
  constructor
  · rw [← Real.norm_eq_abs]
    apply ((fderiv ℝ (χ : X → ℝ) x).le_opNorm v).trans
    rw [hv,mul_one]
    exact (ha x hx).trans ((le_max_left _ _).trans (le_max_right _ _))
  rw [← Real.norm_eq_abs]
  apply ((fderiv ℝ (fderiv ℝ (χ : X → ℝ)) x).le_opNorm₂ v w).trans
  rw [hv,hw,mul_one,mul_one]
  exact (hb x hx).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem remainder_bound {x v w : X} {a b : ℝ}
    (h₁ : |fderiv ℝ (χ : X → ℝ) x v| ≤ b)
    (h₂ : |fderiv ℝ (χ : X → ℝ) x w| ≤ b)
    (h₃ : |fderiv ℝ (fderiv ℝ (χ : X → ℝ)) x v w| ≤ b)
    (hv : |MixedDerivative.slope f v x| ≤ a)
    (hw : |MixedDerivative.slope f w x| ≤ a) (hf : |f x| ≤ a) :
    |remainder χ f v w x| ≤ 3*b*a := by
  unfold remainder
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  simp only [abs_mul]
  have hb := (abs_nonneg _).trans h₁
  have h₁' := mul_le_mul h₁ hw (abs_nonneg _) hb
  have h₂' := mul_le_mul h₂ hv (abs_nonneg _) hb
  have h₃' := mul_le_mul h₃ hf (abs_nonneg _) hb
  linarith only [h₁',h₂',h₃']

/-- Information at a point of twice differentiability. -/
structure Bounds (E : Submodule ℝ X) (f : X → ℝ) (G : X → X)
    (h : ι → ℝ) (L : ι → X ≃L[ℝ] X) (i : ι) (M : ℝ) (x : X) : Prop where
  split : ∀ v w, partial₂ ((χ : X → ℝ) * potential f h L i) v w x =
    main χ G h L i v w x + remainder χ (potential f h L i) v w x
  error : ∀ v w, ‖v‖ = 1 → ‖w‖ = 1 → |remainder χ (potential f h L i) v w x| ≤ M
  nonneg : ∀ v, 0 ≤ main χ G h L i v v x
  cauchy : ∀ v w, main χ G h L i v w x ^ 2 ≤ main χ G h L i v v x * main χ G h L i w w x
  horizontal : ∀ v ∈ E, ∀ w ∈ E, main χ G h L i v w x = χ x * ⟪fderiv ℝ G (L i x) v,w⟫
  bound : ‖fderiv ℝ G (L i x)‖ ≤ M

variable {χ} {i : ι} {x v w : X} {M : ℝ}

theorem Bounds.first (q : Bounds χ E f G h L i M x) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    let p := partial₂ ((χ : X → ℝ) * potential f h L i)
    ‖p v w x‖ ≤ p v v x + p w w x + 3*M := by
  dsimp only
  rw [Real.norm_eq_abs,q.split,q.split,q.split]
  apply (abs_add_le _ _).trans
  have hd : |main χ G h L i v w x| ≤ main χ G h L i v v x + main χ G h L i w w x := by
    apply (sq_le_sq₀ (abs_nonneg _) (add_nonneg (q.nonneg v) (q.nonneg w))).mp
    rw [sq_abs]
    exact (q.cauchy v w).trans (by nlinarith [q.nonneg v,q.nonneg w])
  linarith only [hd,q.error v w hv hw,(abs_le.mp (q.error v v hv hv)).1,
    (abs_le.mp (q.error w w hw hw)).1]

theorem Bounds.second (q : Bounds χ E f G h L i M x) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (he : v ∈ E) :
    let p := partial₂ ((χ : X → ℝ) * potential f h L i)
    p v w x ^ 2 ≤ 2*M*p w w x + 4*M^2 := by
  dsimp only
  rw [q.split,q.split]
  have h₀ := (norm_nonneg _).trans q.bound
  have hd : main χ G h L i v v x ≤ M := by
    rw [q.horizontal v he v he]
    refine (mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) χ.nonneg).trans ?_
    rw [hv,mul_one]
    apply (mul_le_of_le_one_left (norm_nonneg _) χ.le_one).trans
    exact ((fderiv ℝ G (L i x)).le_opNorm v).trans (by rw [hv,mul_one]; exact q.bound)
  have h₁ := (q.cauchy v w).trans (mul_le_mul_of_nonneg_right hd (q.nonneg w))
  have h₂ := sq_le_sq.mpr ((q.error v w hv hw).trans (le_abs_self _))
  have h₃ := mul_le_mul_of_nonneg_left (abs_le.mp (q.error w w hw hw)).1 h₀
  nlinarith only [h₁,h₂,h₃,sq_nonneg
    (main χ G h L i v w x - remainder χ (potential f h L i) v w x)]

end Cutoff

namespace Scale

variable (s : Scale l E D f G h L α C)
include s

theorem bounded_deriv (χ : ContDiffBump (0:X)) (hr : χ.rOut < α/8) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ i in l, ∀ x ∈ Cutoff.region χ, |potential f h L i x| ≤ a ∧
      ∀ v : X, ‖v‖ = 1 → |MixedDerivative.slope (potential f h L i) v x| ≤ a := by
  obtain ⟨R,hR,hR'⟩ := exists_between hr
  let δ := (R - χ.rOut)/2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hR)
  have hb : closedBall (0:X) R ⊆ strip E α := by
    intro x hx
    have hx' := mem_closedBall.mp hx
    rw [dist_zero_right] at hx'
    exact ((Eᗮ.norm_orthogonalProjectionOnto_apply_le x).trans hx').trans_lt hR'
  obtain ⟨a,ha,hf⟩ := s.bounded_compact (isCompact_closedBall _ _) hb
  refine ⟨max a (2*a/δ).toNNReal,(zero_lt_one.trans_le ha).trans_le (le_max_left _ _),?_⟩
  filter_upwards [hf,s.pos] with i hi hh x hx
  have hu : ConvexOn ℝ (ball 0 R) (potential f h L i) :=
    ((s.profile.convex.comp_linearMap (L i).toLinearEquiv.toLinearMap).subset
      (fun z hz => (hi z (ball_subset_closedBall hz)).1) (convex_ball 0 R)).smul (inv_pos.mpr hh).le
  have hn (z : X) (hz : dist z 0 < R) : |potential f h L i z| ≤ a := by
    obtain ⟨hl,hg⟩ := (hi z (mem_closedBall.mpr hz.le)).2
    exact (abs_of_nonneg hl).trans_le hg
  have hl := hu.lipschitzOnWith_of_abs_le hδ hn
  have hx' := mem_closedBall.mp hx
  refine ⟨(hn x (hx'.trans_lt hR)).trans (le_max_left _ _),?_⟩
  intro v hv
  rw [← Real.norm_eq_abs,MixedDerivative.slope]
  apply ((fderiv ℝ (potential f h L i) x).le_opNorm v).trans
  rw [hv,mul_one]
  apply (norm_fderiv_le_of_lipschitzOn ℝ (isOpen_ball.mem_nhds ?_) hl).trans (le_max_right _ _)
  rw [mem_ball]
  unfold δ
  linarith

theorem bounds [MeasurableSpace X] [BorelSpace X] (χ : ContDiffBump (0:X)) (hr : χ.rOut < α/8) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ i in l,
      Localized ((χ : X → ℝ) * potential f h L i) ∧
      ∀ᵐ x ∂(volume.restrict (Cutoff.region χ)), Cutoff.Bounds χ E f G h L i M x := by
  have hk := Cutoff.compact χ
  obtain ⟨a,ha,hf⟩ := s.bounded_deriv χ hr
  obtain ⟨b,hb,hχ⟩ := Cutoff.cutoff_bound χ
  obtain ⟨m,hm⟩ := s.regular_compact hk
  refine ⟨max (3*b*a) m,by positivity,?_⟩
  filter_upwards [s.localized χ,hf,hm,s.first hk,s.ae_diff hk,s.pos,s.round]
    with i hi hi' hr' hf' hd hh hq
  refine ⟨hi,?_⟩
  rw [ae_restrict_iff' hk.measurableSet]
  filter_upwards [hd] with x hx hx'
  obtain ⟨W,hw,hw',hwD,hl⟩ := hr'.2
  have hg : ∀ᶠ y in 𝓝 (L i x), y ∈ D ∧ HasGradientAt f (G y) y := by
    refine (eventually_of_mem (hw.mem_nhds (hw' hx')) (fun _ hy => hwD hy)).and ?_
    rw [← (L i).map_nhds_eq]
    exact hr'.1 _ hx'
  obtain ⟨hs,hp⟩ := Cutoff.quadratic s.profile.convex hg (hx hx')
  refine ⟨Cutoff.product χ (hf' x hx') (hx hx'),?_,fun v =>
    mul_nonneg χ.nonneg (mul_nonneg (inv_pos.mpr hh).le (hp _)),
    Cutoff.cauchy χ hh hs hp,fun v hv w hw =>
      Cutoff.horizontal χ hh (hq.horizontal _ hv) (hq.horizontal _ hw),
    (norm_fderiv_le_of_lipschitzOn ℝ (hw.mem_nhds (hw' hx')) hl).trans (le_max_right _ _)⟩
  intro v w hv hw
  obtain ⟨h₁,h₃⟩ := hχ x hx' v w hv hw
  have h₂ := (hχ x hx' w v hw hv).1
  obtain ⟨hu,hu'⟩ := hi' x hx'
  exact (Cutoff.remainder_bound χ h₁ h₂ h₃ (hu' _ hv) (hu' _ hw) hu).trans (le_max_left _ _)

end Scale
end Dar.Sections
