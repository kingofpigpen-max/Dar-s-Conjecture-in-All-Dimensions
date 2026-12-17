module

public import Dar.FormReflection
public import Mathlib.Analysis.Normed.Affine.Convex
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

/-!
# Reflection on the Euclidean half-space

The even extension of a Lipschitz coefficient is Lipschitz. For an
odd coefficient the same holds provided it vanishes on the hyperplane.
In either case the original Lipschitz constant is preserved.
-/

open MeasureTheory Set Submodule
open scoped RealInnerProductSpace NNReal

namespace Dar.Forms.Halfspace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (e : E)

abbrev mirror : E ≃ₗᵢ[ℝ] E := (ℝ ∙ e)ᗮ.reflection

theorem mirror_height (x : E) : ⟪e,mirror e x⟫ = -⟪e,x⟫ := by
  have h := (mirror e).inner_map_map e x
  rw [show mirror e e = -e from reflection_orthogonalComplement_singleton_eq_neg e,
    inner_neg_left] at h
  rw [← h,neg_neg]

theorem fixed {x : E} (hx : ⟪e,x⟫ = 0) : mirror e x = x :=
  reflection_mem_subspace_eq_self (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hx)

def extend (σ : ℝ) (f : E → ℝ) (x : E) : ℝ :=
  if 0 ≤ ⟪e,x⟫ then f x else σ * f (mirror e x)

variable {K : ℝ≥0} {f : E → ℝ} {σ : ℝ}

theorem extend_nonpos (hb : ∀ x, ⟪e,x⟫ = 0 → σ * f x = f x)
    {x : E} (hx : ⟪e,x⟫ ≤ 0) : extend e σ f x = σ * f (mirror e x) := by
  rcases hx.eq_or_lt with h|h
  · simp [extend,h,fixed e h,hb x h]
  exact ite_eq_right (not_le.mpr h)

theorem extend_parity (hs : σ * σ = 1) (hb : ∀ x, ⟪e,x⟫ = 0 → σ * f x = f x)
    (x : E) : extend e σ f (mirror e x) = σ * extend e σ f x := by
  rcases le_total 0 ⟪e,x⟫ with h|h
  · have hx : ⟪e,mirror e x⟫ ≤ 0 := by rw [mirror_height]; exact neg_nonpos.mpr h
    rw [extend_nonpos e hb hx]
    simp [mirror,extend,h]
  · rw [extend_nonpos e hb h,← mul_assoc,hs,one_mul]
    simp [extend,mirror_height,h]

theorem extend_lipschitz (hs : |σ| = 1) (hb : ∀ x, ⟪e,x⟫ = 0 → σ * f x = f x)
    (hf : LipschitzOnWith K f {x | 0 ≤ ⟪e,x⟫}) : LipschitzWith K (extend e σ f) := by
  let g := extend e σ f
  have hp (x y : E) (hx : 0 ≤ ⟪e,x⟫) (hy : 0 ≤ ⟪e,y⟫) :
      dist (g x) (g y) ≤ (K : ℝ) * dist x y := by
    simpa only [g,extend,ite_eq_left hx,ite_eq_left hy] using hf.dist_le_mul x hx y hy
  have hn (x y : E) (hx : ⟪e,x⟫ ≤ 0) (hy : ⟪e,y⟫ ≤ 0) :
      dist (g x) (g y) ≤ (K : ℝ) * dist x y := by
    have hx' : 0 ≤ ⟪e,mirror e x⟫ := by rw [mirror_height]; exact neg_nonneg.mpr hx
    have hy' : 0 ≤ ⟪e,mirror e y⟫ := by rw [mirror_height]; exact neg_nonneg.mpr hy
    unfold g
    rw [extend_nonpos e hb hx,extend_nonpos e hb hy,Real.dist_eq,← mul_sub,abs_mul,
      hs,one_mul,← Real.dist_eq]
    simpa only [(mirror e).isometry.dist_eq] using hf.dist_le_mul _ hx' _ hy'
  have hnp (x y : E) (hx : ⟪e,x⟫ ≤ 0) (hy : 0 ≤ ⟪e,y⟫) :
      dist (g x) (g y) ≤ (K : ℝ) * dist x y := by
    obtain ⟨z,hz,he⟩ := (convex_segment x y).isPreconnected.intermediate_value
      (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
      (f := fun a => ⟪e,a⟫) (by fun_prop) (show (0 : ℝ) ∈ Icc ⟪e,x⟫ ⟪e,y⟫ from ⟨hx,hy⟩)
    have hz0 : ⟪e,z⟫ = 0 := he
    refine (dist_triangle (g x) (g z) (g y)).trans ?_
    rw [← dist_add_dist_of_mem_segment hz,mul_add]
    exact add_le_add (hn _ _ hx hz0.le) (hp _ _ hz0.ge hy)
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rcases le_total 0 ⟪e,x⟫ with hx|hx <;> rcases le_total 0 ⟪e,y⟫ with hy|hy
  · exact hp _ _ hx hy
  · rw [dist_comm,dist_comm x]
    exact hnp _ _ hy hx
  · exact hnp _ _ hx hy
  · exact hn _ _ hx hy

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem integral_even (he : e ≠ 0) (hf : Integrable f) (hp : ∀ x, f (mirror e x) = f x) :
    (∫ x, f x) = 2 * ∫ x in {x | 0 ≤ ⟪e,x⟫}, f x := by
  let A := {x : E | 0 ≤ ⟪e,x⟫}
  have hA : MeasurableSet A := isClosed_le continuous_const (by fun_prop) |>.measurableSet
  have hm : volume {x : E | ⟪e,x⟫ = 0} = 0 := by
    let L := innerSL ℝ e
    have hk : LinearMap.ker L.toLinearMap ≠ ⊤ := by
      intro hk
      have hx : e ∈ LinearMap.ker L.toLinearMap := by rw [hk]; exact mem_top
      have he0 : ⟪e,e⟫ = 0 := hx
      exact he (inner_self_eq_zero.mp he0)
    exact Measure.addHaar_submodule volume _ hk
  have hpre : (mirror e) ⁻¹' A =ᵐ[volume] Aᶜ := by
    have ha : ∀ᵐ x ∂volume, ⟪e,x⟫ ≠ 0 := by
      rw [ae_iff]
      simpa only [ne_eq,not_not] using hm
    filter_upwards [ha] with x hx
    show (0 ≤ ⟪e,mirror e x⟫) ↔ ¬0 ≤ ⟪e,x⟫
    rw [mirror_height,neg_nonneg,not_le,le_iff_lt_or_eq]
    simp [hx]
  have hi := (mirror e).measurePreserving.setIntegral_preimage_emb
    (mirror e).toHomeomorph.measurableEmbedding f A
  simp_rw [hp] at hi
  rw [setIntegral_congr_set hpre] at hi
  rw [← integral_add_compl hA hf,hi,two_mul]

end

end Dar.Forms.Halfspace
