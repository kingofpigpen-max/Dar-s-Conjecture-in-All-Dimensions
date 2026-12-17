module

public import Dar.Bodies
public import Mathlib.Algebra.Order.Group.Pointwise.Interval
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section

/-!
# Products with intervals

We use the first coordinate of ℝⁿ⁺¹ for the interval and the remaining
coordinates for the base. Translation, intersection and Minkowski addition
act separately on the two factors. Taking a point in dimension zero for
the base gives the one-dimensional pair in the same construction.
-/

open MeasureTheory Set
open scoped Pointwise

namespace Dar
namespace Prism

variable {n : ℕ}

private def tail (x : Space (n + 1)) : Space n := fun i => x i.succ

private def join (a : ℝ) (x : Space n) : Space (n + 1) :=
  Fin.cases (motive := fun _ => ℝ) a x

private theorem join_eq {x y : Space (n + 1)} (h₀ : x 0 = y 0) (ht : tail x = tail y) :
    x = y := by
  funext i
  cases i using Fin.cases with
  | zero => exact h₀
  | succ i => exact congrFun ht i

private def prism (I : Set ℝ) (X : Set (Space n)) : Set (Space (n + 1)) :=
  {x | x 0 ∈ I ∧ tail x ∈ X}

private theorem join_mem {a : ℝ} {x : Space n} {I : Set ℝ} {X : Set (Space n)}
    (ha : a ∈ I) (hx : x ∈ X) : join a x ∈ prism I X := by
  exact ⟨ha, hx⟩

private theorem compact_prism {I : Set ℝ} {X : Set (Space n)}
    (hI : IsCompact I) (hX : IsCompact X) : IsCompact (prism I X) := by
  let f : ℝ × Space n → Space (n + 1) := fun p => join p.1 p.2
  have hf : Continuous f := by
    apply continuous_pi
    intro i
    cases i using Fin.cases with
    | zero => exact continuous_fst
    | succ i => exact (continuous_apply i).comp continuous_snd
  have he : f '' (I ×ˢ X) = prism I X := by
    ext x
    constructor
    · rintro ⟨⟨a, y⟩, ⟨ha, hy⟩, rfl⟩
      exact join_mem ha hy
    · intro hx
      exact ⟨(x 0, tail x), hx, join_eq rfl rfl⟩
  rw [← he]
  exact (hI.prod hX).image hf

private theorem convex_prism {I : Set ℝ} {X : Set (Space n)}
    (hI : Convex ℝ I) (hX : Convex ℝ X) : Convex ℝ (prism I X) := by
  intro x hx y hy a b ha hb hab
  exact ⟨hI hx.1 hy.1 ha hb hab, hX hx.2 hy.2 ha hb hab⟩

private theorem interior_prism {I : Set ℝ} {X : Set (Space n)}
    (hI : (interior I).Nonempty) (hX : (interior X).Nonempty) :
    (interior (prism I X)).Nonempty := by
  have h₀ : Continuous (fun x : Space (n + 1) => x 0) := continuous_apply _
  have ht : Continuous (tail (n := n)) := continuous_pi fun i => continuous_apply i.succ
  have hopen : IsOpen (prism (interior I) (interior X)) :=
    (isOpen_interior.preimage h₀).inter (isOpen_interior.preimage ht)
  have hsub : prism (interior I) (interior X) ⊆ prism I X :=
    fun _ hx => ⟨interior_subset hx.1, interior_subset hx.2⟩
  obtain ⟨a, ha⟩ := hI
  obtain ⟨x, hx⟩ := hX
  exact ⟨join a x, interior_maximal hsub hopen (join_mem ha hx)⟩

private theorem add_prism (I J : Set ℝ) (X Y : Set (Space n)) :
    prism I X + prism J Y = prism (I + J) (X + Y) := by
  ext z
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨⟨x 0, hx.1, y 0, hy.1, rfl⟩, ⟨tail x, hx.2, tail y, hy.2, rfl⟩⟩
  · rintro ⟨⟨a, ha, b, hb, hab⟩, ⟨x, hx, y, hy, hxy⟩⟩
    exact ⟨join a x, join_mem ha hx, join b y, join_mem hb hy, join_eq hab hxy⟩

private theorem inter_shift (I J : Set ℝ) (X Y : Set (Space n)) (z : Space (n + 1)) :
    prism I X ∩ shift z (prism J Y) =
      prism (I ∩ shift (z 0) J) (X ∩ shift (tail z) Y) := by
  ext x
  constructor
  · rintro ⟨hx, y, hy, rfl⟩
    exact ⟨⟨hx.1, y 0, hy.1, rfl⟩, ⟨hx.2, tail y, hy.2, rfl⟩⟩
  · rintro ⟨⟨ha, b, hb, hab⟩, ⟨hx, y, hy, hxy⟩⟩
    exact ⟨⟨ha, hx⟩, join b y, join_mem hb hy, join_eq hab hxy⟩

private theorem volume_prism (I : Set ℝ) (X : Set (Space n)) :
    volume.real (prism I X) = volume.real I * volume.real X := by
  have h : volume (prism I X) = volume (I ×ˢ X) :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).measure_preimage_equiv
      (I ×ˢ X)
  rw [Measure.real, h, Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul]
  rfl

private theorem length_Icc {t : ℝ} (ht : 0 ≤ t) : volume.real (Icc 0 t) = t := by
  rw [Real.volume_real_Icc_of_le ht, sub_zero]

private theorem interior_interval {t : ℝ} (ht : 0 < t) : (interior (Icc 0 t)).Nonempty :=
  ⟨t / 2, interior_maximal Ioo_subset_Icc_self isOpen_Ioo ⟨half_pos ht, half_lt_self ht⟩⟩

-- The unit interval is contained in the longer interval at translation zero.
-- Under any other translation the intersection still has length at most one.
private theorem maximum_prism (P : Bodies n) {t : ℝ} (ht : 1 ≤ t) :
    IsGreatest (range fun z =>
      volume.real (prism (Icc 0 t) P.K ∩ shift z (prism (Icc 0 1) P.L))) P.M := by
  constructor
  · obtain ⟨v, hv⟩ := P.maximum.1
    refine ⟨join 0 v, ?_⟩
    have he : Icc 0 t ∩ shift 0 (Icc 0 1) = Icc 0 1 := by
      have hsub : Icc (0 : ℝ) 1 ⊆ Icc 0 t := Icc_subset_Icc le_rfl ht
      simpa [shift] using inter_eq_right.mpr hsub
    dsimp only
    rw [inter_shift]
    change volume.real (prism (Icc 0 t ∩ shift 0 (Icc 0 1)) (P.K ∩ shift v P.L)) = P.M
    rw [he, volume_prism, length_Icc zero_le_one, one_mul]
    exact hv
  · rintro _ ⟨z, rfl⟩
    have hv : volume (shift (z 0) (Icc 0 1)) = volume (Icc (0 : ℝ) 1) := by
      rw [shift, Set.image_add_left, measure_preimage_add]
    have hlen : volume.real (Icc 0 t ∩ shift (z 0) (Icc 0 1)) ≤ 1 := by
      calc
        _ ≤ volume.real (shift (z 0) (Icc 0 1)) :=
          measureReal_mono inter_subset_right (by rw [hv]; exact isCompact_Icc.measure_lt_top.ne)
        _ = volume.real (Icc (0 : ℝ) 1) := by rw [Measure.real, hv]; rfl
        _ = 1 := length_Icc zero_le_one
    dsimp only
    rw [inter_shift, volume_prism]
    exact (mul_le_mul hlen (P.maximum.2 (mem_range_self (tail z))) measureReal_nonneg
      zero_le_one).trans_eq (one_mul _)

private theorem sum_prism (P : Bodies n) {t : ℝ} (ht : 1 ≤ t) :
    volume.real (prism (Icc 0 t) P.K + prism (Icc 0 1) P.L) =
      volume.real (P.K + P.L) * (1 + t) := by
  have ht₀ : 0 ≤ t := zero_le_one.trans ht
  rw [add_prism, Icc_add_Icc ht₀ zero_le_one, zero_add, volume_prism,
    length_Icc (add_nonneg ht₀ zero_le_one), add_comm t, mul_comm]

private noncomputable def liftPair (P : Bodies n) {t : ℝ} (ht : 1 ≤ t) : Bodies (n + 1) where
  K := prism (Icc 0 t) P.K
  L := prism (Icc 0 1) P.L
  compactK := compact_prism isCompact_Icc P.compactK
  compactL := compact_prism isCompact_Icc P.compactL
  convexK := convex_prism (convex_Icc _ _) P.convexK
  convexL := convex_prism (convex_Icc _ _) P.convexL
  intK := interior_prism (interior_interval (zero_lt_one.trans_le ht)) P.intK
  intL := interior_prism (interior_interval zero_lt_one) P.intL
  M := P.M
  maximum := maximum_prism P ht
  posM := P.posM
  posSum := by
    rw [sum_prism P ht]
    exact mul_pos P.posSum (add_pos zero_lt_one (zero_lt_one.trans_le ht))

private theorem product_prism (P : Bodies n) {t : ℝ} (ht : 1 ≤ t) :
    (liftPair P ht).volumes.prodVol = P.volumes.prodVol * t := by
  change volume.real (prism (Icc 0 t) P.K) * volume.real (prism (Icc 0 1) P.L) =
    volume.real P.K * volume.real P.L * t
  rw [volume_prism, volume_prism, length_Icc (zero_le_one.trans ht), length_Icc zero_le_one]
  ring

-- The product measure in dimension zero assigns mass one to the only point.
private theorem point_volume : volume.real (univ : Set (Space 0)) = 1 := by
  rw [Measure.real, volume_pi, Measure.pi_univ]
  simp

private theorem compact_point : IsCompact (univ : Set (Space 0)) := by
  have h : (univ : Set (Space 0)) = {0} := by
    ext z
    exact iff_of_true (mem_univ _) (Subsingleton.elim z 0)
  rw [h]
  exact isCompact_singleton

private noncomputable def pointPair : Bodies 0 where
  K := univ
  L := univ
  compactK := compact_point
  compactL := compact_point
  convexK := convex_univ
  convexL := convex_univ
  intK := by rw [interior_univ]; exact univ_nonempty
  intL := by rw [interior_univ]; exact univ_nonempty
  M := 1
  maximum := by
    have h (z : Space 0) : volume.real (univ ∩ shift z univ) = 1 := by
      rw [univ_inter, shift, Set.image_add_left, preimage_univ, point_volume]
    exact ⟨⟨0, h 0⟩, by rintro _ ⟨z, rfl⟩; exact (h z).le⟩
  posM := zero_lt_one
  posSum := by rw [univ_add_univ, point_volume]; exact zero_lt_one

end Prism

open Prism

/-- The interval pair and every prism required in the dimension induction.
The two lengths are w / (1 - w) and 1, with the longer interval first. -/
theorem Geometry.products (G : Geometry) (w : ℝ) (hw : 1 / 2 < w) (hw' : w < 1) :
    (G.data w).Products w := by
  have ht : 1 ≤ w / (1 - w) := (one_le_div (sub_pos.mpr hw')).mpr (by linarith)
  constructor
  · refine ⟨liftPair pointPair ht, ?_, ?_, rfl⟩
    · have h : pointPair.volumes.prodVol = 1 := by
        change volume.real (univ : Set (Space 0)) * volume.real (univ : Set (Space 0)) = 1
        rw [point_volume, one_mul]
      exact (product_prism pointPair ht).trans (by rw [h, one_mul])
    · have h : volume.real (pointPair.K + pointPair.L) = 1 := by
        change volume.real ((univ : Set (Space 0)) + univ) = 1
        rw [univ_add_univ, point_volume]
      exact (sum_prism pointPair ht).trans (by rw [h, one_mul])
  · intro j _ P
    exact ⟨liftPair P ht, product_prism P ht, sum_prism P ht, rfl⟩

end Dar
