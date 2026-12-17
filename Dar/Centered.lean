module

public import Dar.Bodies
public import Mathlib.Analysis.Convex.Body
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Convex.Measure

@[expose] public section

/-!
# Centering a pair at maximum intersection

First take a maximizing translate and choose a point in the interior of
the intersection. Translate this point to zero in both bodies, then
pass from product coordinates to Euclidean space. The coordinate map
preserves volume, commutes with addition and carries all translations
of the second body to translations in the new coordinates.
-/

open MeasureTheory Set
open scoped Pointwise

namespace Dar.Bodies

local notation "𝔼" n:arg => EuclideanSpace ℝ (Fin n)
variable {n : ℕ}

private noncomputable def toEuclidean : Space n ≃L[ℝ] 𝔼 n :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm

private noncomputable def translatedBody (s : Set (Space n)) (a : Space n)
    (hconv : Convex ℝ s) (hcmp : IsCompact s) (hi : (interior s).Nonempty) :
    ConvexBody (𝔼 n) where
  carrier := toEuclidean '' (a +ᵥ s)
  convex' := (hconv.vadd a).linear_image toEuclidean.toLinearEquiv.toLinearMap
  isCompact' := (hcmp.vadd a).image toEuclidean.continuous
  nonempty' := (hi.mono interior_subset).vadd_set.image _

private theorem translated_volume (s : Set (Space n)) (a : Space n) :
    volume.real (toEuclidean '' (a +ᵥ s)) = volume.real s := by
  have hp : MeasurePreserving (toEuclidean (n := n)) volume volume :=
    PiLp.volume_preserving_toLp (Fin n)
  have he := hp.measure_preimage_emb toEuclidean.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (toEuclidean '' (a +ᵥ s))
  rw [Set.preimage_image_eq _ toEuclidean.injective, measure_vadd] at he
  exact congrArg ENNReal.toReal he.symm

private theorem translated_sum (s t : Set (Space n)) (a b : Space n) :
    (a +ᵥ s) + (b +ᵥ t) = (a + b) +ᵥ (s + t) := by
  ext x
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨u + v, add_mem_add hu hv, add_add_add_comm a b u v⟩
  · rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, rfl⟩
    exact ⟨a + u, ⟨u, hu, rfl⟩, b + v, ⟨v, hv, rfl⟩, add_add_add_comm a u b v⟩

private theorem translated_image (s : Set (Space n)) (z : 𝔼 n) :
    z +ᵥ (toEuclidean '' s) = toEuclidean '' (toEuclidean.symm z +ᵥ s) := by
  change (z + ·) '' (toEuclidean '' s) = toEuclidean '' ((toEuclidean.symm z + ·) '' s)
  rw [image_image, image_image]
  simp only [map_add, ContinuousLinearEquiv.apply_symm_apply]

private theorem translated_interior {s : Set (Space n)} {x : Space n} (hx : x ∈ interior s) :
    0 ∈ interior (toEuclidean '' (-x +ᵥ s)) := by
  change 0 ∈ interior (toEuclidean.toHomeomorph '' (-x +ᵥ s))
  rw [← toEuclidean.toHomeomorph.image_interior, interior_vadd]
  exact ⟨0, mem_vadd_set.mpr ⟨x, hx, neg_add_cancel _⟩, map_zero toEuclidean⟩

/-- A normalized pair in maximum position, retaining the translations
that identify its two members with the original bodies. -/
theorem centered_translates (P : Bodies n) (_hn : 1 ≤ n) (hm : P.M = 1) :
    ∃ (a b : Space n) (K L C : ConvexBody (𝔼 n)),
      (K : Set (𝔼 n)) = WithLp.toLp 2 '' (a +ᵥ P.K) ∧
      (L : Set (𝔼 n)) = WithLp.toLp 2 '' (b +ᵥ P.L) ∧
      volume.real (K : Set (𝔼 n)) = volume.real P.K ∧
      volume.real (L : Set (𝔼 n)) = volume.real P.L ∧
      volume.real (↑(K + L) : Set (𝔼 n)) = P.volumes.sumVol ∧
      (C : Set (𝔼 n)) = (K : Set (𝔼 n)) ∩ (L : Set (𝔼 n)) ∧
      (0 : 𝔼 n) ∈ interior (C : Set (𝔼 n)) ∧
      volume.real (C : Set (𝔼 n)) = 1 ∧
      ∀ z : 𝔼 n, volume.real ((K : Set (𝔼 n)) ∩ (z +ᵥ (L : Set (𝔼 n)))) ≤ 1 := by
  obtain ⟨v, hv⟩ := P.maximum.1
  let S := P.K ∩ (v +ᵥ P.L)
  have hS : volume.real S = 1 := hv.trans hm
  have hpos : 0 < volume S := by
    apply pos_iff_ne_zero.mpr
    intro hz
    simp [Measure.real, hz] at hS
  obtain ⟨x, hx⟩ := ((P.convexK.inter (P.convexL.vadd v)).addHaar_pos_iff_interior_nonempty
    (μ := volume)).mp hpos
  let a := -x
  let b := a + v
  let K := translatedBody P.K a P.convexK P.compactK P.intK
  let L := translatedBody P.L b P.convexL P.compactL P.intL
  have hKL : (K : Set (𝔼 n)) ∩ (L : Set (𝔼 n)) = toEuclidean '' (a +ᵥ S) := by
    unfold S
    rw [vadd_set_inter, vadd_vadd, image_inter toEuclidean.injective]
    rfl
  have h₀ : (0 : 𝔼 n) ∈ interior ((K : Set (𝔼 n)) ∩ (L : Set (𝔼 n))) := by
    rw [hKL]
    exact translated_interior hx
  let C : ConvexBody (𝔼 n) :=
    ⟨_, K.convex.inter L.convex, K.isCompact.inter L.isCompact, ⟨0, interior_subset h₀⟩⟩
  refine ⟨a, b, K, L, C, rfl, rfl, translated_volume P.K a, translated_volume P.L b,
    ?_, rfl, h₀, ?_, ?_⟩
  · rw [ConvexBody.coe_add]
    change volume.real (toEuclidean '' (a +ᵥ P.K) + toEuclidean '' (b +ᵥ P.L)) = _
    rw [← image_add toEuclidean, translated_sum, translated_volume]
    rfl
  · change volume.real ((K : Set (𝔼 n)) ∩ (L : Set (𝔼 n))) = 1
    rw [hKL, translated_volume, hS]
  · intro z
    have he : (K : Set (𝔼 n)) ∩ (z +ᵥ (L : Set (𝔼 n))) =
        toEuclidean '' (a +ᵥ (P.K ∩ ((toEuclidean.symm z + v) +ᵥ P.L))) := by
      change (toEuclidean '' (a +ᵥ P.K)) ∩ (z +ᵥ (toEuclidean '' (b +ᵥ P.L))) = _
      rw [translated_image, vadd_set_inter, image_inter toEuclidean.injective,
        vadd_vadd, vadd_vadd, show toEuclidean.symm z + b = a + (toEuclidean.symm z + v)
          from add_left_comm _ _ _]
    rw [he, translated_volume, ← hm]
    exact P.maximum.2 (mem_range_self (toEuclidean.symm z + v))

/-- A maximum intersection of unit volume, centered at an interior point,
with the original volumes of the two bodies and of their Minkowski sum. -/
theorem centered (P : Bodies n) (hn : 1 ≤ n) (hm : P.M = 1) :
    ∃ K L C : ConvexBody (𝔼 n),
      volume.real (K : Set (𝔼 n)) = volume.real P.K ∧
      volume.real (L : Set (𝔼 n)) = volume.real P.L ∧
      volume.real (↑(K + L) : Set (𝔼 n)) = P.volumes.sumVol ∧
      (C : Set (𝔼 n)) = (K : Set (𝔼 n)) ∩ (L : Set (𝔼 n)) ∧
      (0 : 𝔼 n) ∈ interior (C : Set (𝔼 n)) ∧
      volume.real (C : Set (𝔼 n)) = 1 ∧
      ∀ z : 𝔼 n, volume.real ((K : Set (𝔼 n)) ∩ (z +ᵥ (L : Set (𝔼 n)))) ≤ 1 := by
  obtain ⟨_, _, K, L, C, _, _, h⟩ := P.centered_translates hn hm
  exact ⟨K, L, C, h⟩

end Dar.Bodies
