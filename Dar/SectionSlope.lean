module

public import Dar.SectionAffine
public import Dar.SectionFirstMoment
public import Dar.MixedSmooth
public import Mathlib.Analysis.Calculus.Rademacher

@[expose] public section

/-!
# Differentiability after normalization

The first derivative is Lipschitz on every fixed compact set once
the height is sufficiently small. Rademacher's theorem applies in
the original variables before pulling the derivative back.
-/

open Set Filter Topology MeasureTheory Metric
open scoped RealInnerProductSpace Pointwise NNReal ENNReal

namespace Dar.Sections

variable {X ι : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] {D : Set X} {f : X → ℝ} {G : X → X} {E : Submodule ℝ X}
  {l : Filter ι} {h : ι → ℝ} {L : ι → X ≃L[ℝ] X} {α C : ℝ}

noncomputable def row (E : Submodule ℝ X) (H : X →L[ℝ] X) :=
  E.orthogonalProjectionOnto.comp (H.comp E.subtypeL)

namespace Scale
variable (s : Scale l E D f G h L α C)
include s

theorem regular_compact {K : Set X} (hk : IsCompact K) :
    ∃ M : ℝ≥0, ∀ᶠ i in l,
      (∀ x ∈ K, ∀ᶠ y in 𝓝 x, HasGradientAt f (G (L i y)) (L i y)) ∧
      (∃ W : Set X, IsOpen W ∧ MapsTo (L i) K W ∧ W ⊆ D ∧ LipschitzOnWith M G W) := by
  obtain ⟨r,hr,hd,hg,M,hm⟩ := s.profile.regular
  refine ⟨M,?_⟩
  filter_upwards [s.shrink_compact hk (ball_mem_nhds (0:X) hr)] with i hi
  refine ⟨?_,_,isOpen_ball,fun x hx => hi x hx,ball_subset_closedBall.trans hd,hm.mono ball_subset_closedBall⟩
  intro x hx
  filter_upwards [(L i).continuous.continuousAt.preimage_mem_nhds
    (isOpen_ball.mem_nhds (hi x hx))] with y hy
  exact hg _ (ball_subset_closedBall hy)

omit s in
theorem hasDeriv {i : ι} {x : X} (hg : HasGradientAt f (G (L i x)) (L i x)) :
    HasFDerivAt (potential f h L i)
      ((h i)⁻¹ • (InnerProductSpace.toDual ℝ X (G (L i x))).comp (L i).toContinuousLinearMap) x :=
  (hg.hasFDerivAt.comp x (L i).hasFDerivAt).const_smul (h i)⁻¹

theorem first {K : Set X} (hk : IsCompact K) :
    ∀ᶠ i in l, ∀ x ∈ K, ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (potential f h L i) y ∧
      ∀ v, fderiv ℝ (potential f h L i) y v = (h i)⁻¹ * ⟪G (L i y),L i v⟫ := by
  obtain ⟨_,hr⟩ := s.regular_compact hk
  filter_upwards [hr] with i hi x hx
  filter_upwards [hi.1 x hx] with y hy
  have hd := hasDeriv (h := h) hy
  exact ⟨hd.differentiableAt,fun v => by rw [hd.fderiv]; rfl⟩

theorem slope_horizontal (v : E) {K : Set X} (hk : IsCompact K) :
    ∀ᶠ i in l, ∀ x ∈ K, MixedDerivative.slope (potential f h L i) v.val x =
      ⟪horizontal E G h L i x,v⟫ := by
  filter_upwards [s.first hk,s.round,s.pos] with i hi hr hp x hx
  rw [MixedDerivative.slope,(hi x hx).self_of_nhds.2,hr.horizontal _ v.property,real_inner_smul_right,
    horizontal,real_inner_smul_left,Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
  have hs := Real.sqrt_pos.mpr hp
  field_simp
  rw [Real.sq_sqrt hp.le]

theorem deriv_lip {K : Set X} (hk : IsCompact K) :
    ∀ᶠ i in l, ∃ M : ℝ≥0, LipschitzOnWith M (fderiv ℝ (potential f h L i)) K := by
  obtain ⟨M,hr⟩ := s.regular_compact hk
  filter_upwards [hr] with i hi
  obtain ⟨W,_,hW,_,hl⟩ := hi.2
  let P : X →L[ℝ] X →L[ℝ] ℝ := (h i)⁻¹ •
    ((ContinuousLinearMap.compL ℝ X X ℝ).flip (L i).toContinuousLinearMap).comp
      (InnerProductSpace.toDual ℝ X).toContinuousLinearMap
  have ht := P.lipschitzWith.comp_lipschitzOnWith
    (hl.comp (L i).toContinuousLinearMap.lipschitzWith.lipschitzOnWith hW)
  have he (x : X) (hx : x ∈ K) : fderiv ℝ (potential f h L i) x = P (G (L i x)) :=
    (hasDeriv (hi.1 x hx).self_of_nhds).fderiv
  refine ⟨‖P‖₊ * (M * ‖(L i).toContinuousLinearMap‖₊),?_⟩
  intro x hx y hy
  rw [he x hx,he y hy]
  exact ht hx hy

theorem slope_lip (a : X) {K : Set X} (hk : IsCompact K) :
    ∀ᶠ i in l, ∃ M : ℝ≥0, LipschitzOnWith M (MixedDerivative.slope (potential f h L i) a) K := by
  filter_upwards [s.deriv_lip hk] with i hi
  obtain ⟨M,hm⟩ := hi
  exact ⟨_,(ContinuousLinearMap.apply ℝ ℝ a).lipschitzWith.comp_lipschitzOnWith hm⟩

theorem ae_diff [MeasurableSpace X] [BorelSpace X] {K : Set X} (hk : IsCompact K) :
    ∀ᶠ i in l, ∀ᵐ x ∂volume, x ∈ K → DifferentiableAt ℝ G (L i x) := by
  obtain ⟨_,hr⟩ := s.regular_compact hk
  filter_upwards [hr] with i hi
  obtain ⟨W,ho,hW,_,hl⟩ := hi.2
  have hd : (L i).toContinuousLinearMap.det ≠ 0 := by
    change LinearMap.det (L i : X →ₗ[ℝ] X) ≠ 0
    rw [← LinearEquiv.coe_det]
    exact Units.ne_zero _
  have hq := Measure.ContinuousLinearMap.quasiMeasurePreserving volume (L i).toContinuousLinearMap hd
  filter_upwards [hq.ae hl.ae_differentiableWithinAt_of_mem] with x hx hx'
  exact (hx (hW hx')).differentiableAt (ho.mem_nhds (hW hx'))

omit s in
theorem horizontal_shift_deriv {i : ι} (hr : Round E (Q D f 0 (h i)) (h i) α C (L i))
    (hh : 0 < h i) (x : X) (v : E) (t : ℝ)
    (hd : DifferentiableAt ℝ G (L i (x+t • v.val))) :
    HasDerivAt (fun t : ℝ => horizontal E G h L i (x+t • v.val))
      (row E (fderiv ℝ G (L i (x+t • v.val))) v) t := by
  have hv : HasDerivAt (fun t : ℝ => x+t • v.val) v.val t := by
    simpa only [one_smul] using (((hasDerivAt_id' t).smul_const v.val).const_add x)
  have he := hd.hasFDerivAt.comp_hasDerivAt t ((L i).hasFDerivAt.comp_hasDerivAt t hv)
  have ha := (E.orthogonalProjectionOnto.hasFDerivAt.comp_hasDerivAt t he).const_smul
    (Real.sqrt (h i))⁻¹
  simp only [ContinuousLinearEquiv.coe_coe,hr.horizontal _ v.property,map_smul,
    inv_smul_smul₀ (Real.sqrt_pos.mpr hh).ne'] at ha
  exact ha

end Scale
end Dar.Sections
