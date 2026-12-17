module

public import Dar.Stationarity
import PaperLib.Geometry.Convex.MixedVolume.MinkowskiPolytope

@[expose] public section

/-!
# Uniqueness of the contact measures

Two maximizing positions of the same pair may have different intersection
sets. The surface area measures of the two summands and of their sum are
invariant under the translations relating the positions. At a minimizer,
the Euler–Lagrange equations therefore determine both contact measures
on every nonnegative continuous test. In particular, the splitting on
the common normals is independent of all choices.
-/

open MeasureTheory Set Convex
open scoped Pointwise

namespace Dar.Competitor

variable {n : ℕ} {P : Bodies n} {K L C K' L' C' : ConvexBody (E n)}
variable {μ ν μ' ν' : Measure (U n)} {w : ℝ}


/-- The vanishing first moment of the total area measure implies
balance also for the complementary part. -/
theorem Contacts.symm (h : Contacts K L C μ ν) : Contacts L K C ν μ := by
  refine ⟨h.inside, h.unit, h.split.trans (add_comm _ _), h.right, h.left, ?_⟩
  have := h.finite
  have : IsFiniteMeasure (area C) := isFiniteMeasure_lpSurfaceAreaMeasure 1 C
  have : IsFiniteMeasure ν := isFiniteMeasure_of_le (area C)
    ((Measure.le_add_left le_rfl).trans_eq h.split.symm)
  have hi (ρ : Measure (U n)) [IsFiniteMeasure ρ] : Integrable (fun u : U n => (u : E n)) ρ :=
    continuous_subtype_val.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  have hb : (∫ u : U n, (u : E n) ∂area C) = 0 :=
    integral_coe_lpSurfaceAreaMeasure_one_eq_zero C
  rwa [h.split, integral_add_measure (hi μ) (hi ν), h.balance, add_zero] at hb

private theorem translated {X : Set (Space n)} {a b : Space n}
    (hK : (K : Set (E n)) = WithLp.toLp 2 '' (a +ᵥ X))
    (hK' : (K' : Set (E n)) = WithLp.toLp 2 '' (b +ᵥ X)) :
    ∃ z : E n, K' = z +ᵥ K := by
  refine ⟨WithLp.toLp 2 (b - a), SetLike.coe_injective ?_⟩
  rw [ConvexBody.coe_vadd, hK, hK']
  have he : b +ᵥ X = (b - a) +ᵥ (a +ᵥ X) := by rw [vadd_vadd, sub_add_cancel]
  rw [he]
  change WithLp.toLp 2 '' (((b - a) + ·) '' (a +ᵥ X)) =
    (WithLp.toLp 2 (b - a) + ·) '' (WithLp.toLp 2 '' (a +ᵥ X))
  rw [image_image, image_image]
  simp only [WithLp.toLp_add]

private theorem translated_add (x y : E n) (K L : ConvexBody (E n)) :
    (x +ᵥ K) + (y +ᵥ L) = (x + y) +ᵥ (K + L) := by
  apply SetLike.coe_injective
  rw [ConvexBody.coe_add, ConvexBody.coe_vadd, ConvexBody.coe_vadd, ConvexBody.coe_vadd,
    ConvexBody.coe_add]
  ext p
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨u + v, add_mem_add hu hv, add_add_add_comm x y u v⟩
  · rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, rfl⟩
    exact ⟨x + u, ⟨u, hu, rfl⟩, y + v, ⟨v, hv, rfl⟩, add_add_add_comm x u y v⟩

private theorem interiors (h : Position P K L C) :
    0 ∈ interior (K : Set (E n)) ∧ 0 ∈ interior (L : Set (E n)) ∧
    0 ∈ interior (↑(K + L) : Set (E n)) := by
  have hi := h.inside
  rw [h.inter, interior_inter] at hi
  refine ⟨hi.1, hi.2, interior_mono ?_ hi.1⟩
  rw [ConvexBody.coe_add]
  intro x hx
  exact ⟨x, hx, 0, interior_subset hi.2, add_zero _⟩

private theorem area_eq_of_translate (hn : 0 < n)
    (hK : 0 ∈ interior (K : Set (E n))) (hK' : 0 ∈ interior (K' : Set (E n)))
    {x : E n} (hx : K' = x +ᵥ K) : area K = area K' := by
  unfold area
  rw [lpSurfaceAreaMeasure_one_eq_areaMeasure hn K hK,
    lpSurfaceAreaMeasure_one_eq_areaMeasure hn K' hK', hx, ConvexBody.areaMeasure_vadd]

private theorem areas (h : Position P K L C) (h' : Position P K' L' C') (hn : 0 < n) :
    area K = area K' ∧ area L = area L' ∧ area (K + L) = area (K' + L') := by
  obtain ⟨a, b, hK, hL⟩ := h.translates
  obtain ⟨a', b', hK', hL'⟩ := h'.translates
  obtain ⟨x, hx⟩ := translated hK hK'
  obtain ⟨y, hy⟩ := translated hL hL'
  obtain ⟨hi, hj, hk⟩ := interiors h
  obtain ⟨hi', hj', hk'⟩ := interiors h'
  exact ⟨area_eq_of_translate hn hi hi' hx, area_eq_of_translate hn hj hj' hy,
    area_eq_of_translate hn hk hk' (x := x + y) (by rw [hx, hy, translated_add])⟩

-- The Euler–Lagrange identities only use nonnegative tests. Taking
-- positive and negative parts recovers every real continuous test.
private theorem measure_eq [IsFiniteMeasure μ] [IsFiniteMeasure μ']
    (h : ∀ f : U n → ℝ, Test f → (∫ u, f u ∂μ) = ∫ u, f u ∂μ') : μ = μ' := by
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  let p : U n → ℝ := fun u => max 0 (f u)
  let q : U n → ℝ := fun u => max 0 (-f u)
  have hp : Test p := .continuous (continuous_const.max f.continuous) (fun _ => le_max_left _ _)
  have hq : Test q := .continuous (continuous_const.max f.continuous.neg) (fun _ => le_max_left _ _)
  have he (u : U n) : f u = p u - q u := by
    unfold p q
    rcases le_total 0 (f u) with hu | hu
    · rw [max_eq_right hu, max_eq_left (neg_nonpos.mpr hu), sub_zero]
    · rw [max_eq_left hu, max_eq_right (neg_nonneg.mpr hu), zero_sub, neg_neg]
  simp only [he]
  rw [integral_sub (hp.integrable μ) (hq.integrable μ),
    integral_sub (hp.integrable μ') (hq.integrable μ'), h p hp, h q hq]

/-- At a minimizer the contact measures are unique even when the
representatives of the pair are chosen in different maximum positions. -/
theorem Position.contacts_unique (h : Position P K L C) (h' : Position P K' L' C')
    (hn : 0 < n) (G : Geometry) (hw : 1/2 < w) (hw' : w < 1)
    (hp : (G.data w).Minimizer w n P)
    (hc : Contacts K L C μ ν) (hc' : Contacts K' L' C' μ' ν') :
    μ = μ' ∧ ν = ν' := by
  have := hc.finite
  have := hc.symm.finite
  have := hc'.finite
  have := hc'.symm.finite
  obtain ⟨hK, hL, hsum⟩ := areas h h' hn
  have hcoef : 2 * w - 1 ≠ 0 := by linarith only [hw]
  have he (f : U n → ℝ) (hf : Test f) :
      (∫ u, f u ∂μ) = (∫ u, f u ∂μ') ∧ (∫ u, f u ∂ν) = (∫ u, f u ∂ν') := by
    have h₁ := h.euler_lagrange hn G hw hw' hp hc hc.symm hf
    have h₂ := h'.euler_lagrange hn G hw hw' hp hc' hc'.symm hf
    rw [hK, hL, hsum] at h₁
    exact ⟨mul_left_cancel₀ hcoef (sub_right_inj.mp (h₁.1.trans h₂.1.symm)),
      mul_left_cancel₀ hcoef (sub_right_inj.mp (h₁.2.trans h₂.2.symm))⟩
  exact ⟨measure_eq (fun f hf => (he f hf).1), measure_eq (fun f hf => (he f hf).2)⟩

/-- Consequently, all maximizing intersections of a fixed minimizing
pair have the same surface area measure. -/
theorem Position.intersection_area_eq (h : Position P K L C) (h' : Position P K' L' C')
    (hn : 0 < n) (G : Geometry) (hw : 1/2 < w) (hw' : w < 1)
    (hp : (G.data w).Minimizer w n P) : area C = area C' := by
  obtain ⟨μ, ν, hc, _⟩ := h.contacts hn
  obtain ⟨μ', ν', hc', _⟩ := h'.contacts hn
  obtain ⟨rfl, rfl⟩ := h.contacts_unique h' hn G hw hw' hp hc hc'
  exact hc.split.trans hc'.split.symm

/-- Existence and uniqueness at a fixed position. -/
theorem Position.existsUnique_contacts (h : Position P K L C) (hn : 0 < n)
    (G : Geometry) (hw : 1/2 < w) (hw' : w < 1) (hp : (G.data w).Minimizer w n P) :
    ∃! m : Measure (U n) × Measure (U n), Contacts K L C m.1 m.2 := by
  obtain ⟨μ, ν, hc, _⟩ := h.contacts hn
  refine ⟨(μ, ν), hc, fun m hm => ?_⟩
  obtain ⟨ha, hb⟩ := h.contacts_unique h hn G hw hw' hp hm hc
  exact Prod.ext ha hb

/-- By Minkowski uniqueness, the intersection itself is determined
up to translation in dimension at least two. -/
theorem Position.intersection_translate (h : Position P K L C) (h' : Position P K' L' C')
    (hn : 2 ≤ n) (G : Geometry) (hw : 1/2 < w) (hw' : w < 1)
    (hp : (G.data w).Minimizer w n P) : ∃ z : E n, z +ᵥ C = C' := by
  have hpos : 0 < n := lt_of_lt_of_le (by decide) hn
  have he := h.intersection_area_eq h' hpos G hw hw' hp
  unfold area at he
  rw [lpSurfaceAreaMeasure_one_eq_areaMeasure hpos C h.inside,
    lpSurfaceAreaMeasure_one_eq_areaMeasure hpos C' h'.inside] at he
  exact ConvexBody.exists_vadd_eq_of_areaMeasure_eq hn ⟨0, h.inside⟩ ⟨0, h'.inside⟩ he

end Dar.Competitor
