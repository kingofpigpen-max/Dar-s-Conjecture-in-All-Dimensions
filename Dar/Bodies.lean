module

public import Dar.Overlap
public import Dar.Induction
public import Dar.Envelope
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

/-!
# The inequality for convex bodies, conditional on geometric inputs

The ambient space is ℝⁿ, with product Lebesgue measure. All quotient data
are computed from the two actual sets. Each pair carries a certificate
that the maximum translated intersection exists and is positive. The
predicate describing the rank of a contact measure and the relation
selecting projections and facets are parameters of the geometric model.
-/

open MeasureTheory Set
open scoped Pointwise ENNReal symmDiff

namespace Dar

abbrev Space (n : ℕ) := Fin n → ℝ

/-- A pair of convex bodies together with its maximum overlap. -/
structure Bodies (n : ℕ) where
  K : Set (Space n)
  L : Set (Space n)
  compactK : IsCompact K
  compactL : IsCompact L
  convexK : Convex ℝ K
  convexL : Convex ℝ L
  intK : (interior K).Nonempty
  intL : (interior L).Nonempty
  M : ℝ
  maximum : IsGreatest (range fun z => volume.real (K ∩ shift z L)) M
  posM : 0 < M
  posSum : 0 < volume.real (K + L)

namespace Bodies

variable {n : ℕ} (P : Bodies n)

theorem max_le : P.M ≤ volume.real P.K ∧ P.M ≤ volume.real P.L := by
  obtain ⟨z, hz⟩ := P.maximum.1
  change volume.real (P.K ∩ shift z P.L) = P.M at hz
  have hv : volume (shift z P.L) = volume P.L := by
    rw [shift, Set.image_add_left, measure_preimage_add]
  rw [← hz]
  constructor
  · exact measureReal_mono inter_subset_left P.compactK.measure_lt_top.ne
  · have h := measureReal_mono (μ := volume) (inter_subset_right (s := P.K)
      (t := shift z P.L)) (by rw [hv]; exact P.compactL.measure_lt_top.ne)
    simpa only [Measure.real, hv] using h

noncomputable def volumes : DarVolumes where
  prodVol := volume.real P.K * volume.real P.L
  sumVol := volume.real (P.K + P.L)
  maxVol := P.M
  prod_pos := mul_pos (P.posM.trans_le P.max_le.1) (P.posM.trans_le P.max_le.2)
  sum_pos := P.posSum
  max_pos := P.posM

/-- The additive Dar bound. -/
def Bound : Prop :=
  P.M ^ (n : ℝ)⁻¹ + (volume.real P.K * volume.real P.L) ^ (n : ℝ)⁻¹ /
    P.M ^ (n : ℝ)⁻¹ ≤ volume.real (P.K + P.L) ^ (n : ℝ)⁻¹

theorem bound_iff (hn : 0 < n) :
    P.Bound ↔ ∀ w : ℝ, 1 / 2 < w → w < 1 → 1 ≤ P.volumes.quotient w n := by
  unfold Bound
  rw [dar_volume_iff_product hn P.posM P.max_le.1 P.max_le.2 P.posSum.le]
  refine forall_congr' fun w => forall_congr' fun _ => forall_congr' fun _ => ?_
  rw [DarVolumes.quotient, le_div_iff₀ (Real.rpow_pos_of_pos P.volumes.prod_pos _), one_mul]
  rfl

end Bodies

/-- The two geometric predicates of the induction. Dar.Model realizes them
by the rank of a contact support and by surface area integrals. -/
structure Geometry where
  line : ∀ n, Bodies n → Prop
  sectionPair : ∀ j, Bodies (j + 1) → Bodies j → ℝ → Prop

namespace Geometry

variable (G : Geometry)

/-- The infimum ranges over all pairs, with one common fixed weight. -/
noncomputable def data (w : ℝ) : DimData Bodies where
  vol _ P := P.volumes
  D n := sInf (range fun P : Bodies n => P.volumes.quotient w n)
  maximumPosition _ P := volume.real (P.K ∩ P.L) = P.M
  rankOne := G.line
  slice := G.sectionPair

/-- Nonemptiness in each dimension follows already from the product input. -/
theorem best {w : ℝ} (hw : 1 / 2 < w) (hw' : w < 1)
    (hp : (G.data w).Products w) : (G.data w).Best w := by
  have inhabited : ∀ j, 1 ≤ j → Nonempty (Bodies j) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact ⟨hp.interval.choose⟩
    | succ j hj ih => exact ⟨(hp.prism j hj ih.some).choose⟩
  constructor
  · intro j _ P
    apply csInf_le _ (mem_range_self P)
    use 0
    rintro _ ⟨Q, rfl⟩
    change 0 ≤ Q.volumes.quotient w j
    unfold DarVolumes.quotient
    have hx := Q.volumes.prod_pos
    have hy := Q.volumes.sum_pos
    have hz := Q.volumes.max_pos
    have hw₀ : 0 < w := by linarith
    have hr : 0 < 1 - w := sub_pos.mpr hw'
    positivity
  · intro j hj d hd
    change d ≤ sInf (range fun P : Bodies j => P.volumes.quotient w j)
    refine le_csInf ⟨_, (inhabited j hj).some, rfl⟩ ?_
    rintro _ ⟨P, rfl⟩
    exact hd P

/-- The assumptions for the abstract reduction. -/
structure Inputs : Prop where
  products : ∀ w : ℝ, 1 / 2 < w → w < 1 → (G.data w).Products w
  scalar : ∀ w : ℝ, 1 / 2 < w → w < 1 → (G.data w).Scalar w
  exclusion : ∀ w : ℝ, 1 / 2 < w → w < 1 → (G.data w).Exclusion w
  existence : ∀ w : ℝ, 1 / 2 < w → w < 1 → (G.data w).RankOneExists w

/-- From the planar theorem and the geometric inputs to Dar's inequality
for every pair of convex bodies in dimension n ≥ 2. -/
theorem dar_of_plane (h : G.Inputs) (plane : ∀ P : Bodies 2, P.Bound)
    {n : ℕ} (hn : 2 ≤ n) (P : Bodies n) : P.Bound := by
  apply (P.bound_iff (by omega)).mpr
  intro w hw hw'
  have hp := h.products w hw hw'
  have hplane : (G.data w).Plane w :=
    fun Q => (Q.bound_iff (by decide)).mp (plane Q) w hw hw'
  have hbest := G.best hw hw' hp
  obtain ⟨hstep, hbase⟩ := (G.data w).best_eq_plane hw hw' hbest hp hplane
    (h.scalar w hw hw') (h.exclusion w hw hw') (h.existence w hw hw') hn
  exact (hstep.trans hbase).symm.le.trans (hbest.lower n (by omega) P)

end Geometry

end Dar
