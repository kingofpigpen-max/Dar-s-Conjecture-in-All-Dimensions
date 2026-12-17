module

public import Dar.Model
public import Dar.Nonzero
public import Dar.Uniqueness

@[expose] public section

/-!
# Contact rank at a minimizer

Below the unit threshold both contact measures are nonzero. Uniqueness
across maximum positions then identifies the minimum in `contactRank`
with the smaller dimension of the two supports at any one position.
-/

open MeasureTheory Set
open scoped Pointwise

namespace Dar
open Competitor

variable {n : ℕ} {P : Bodies n} {K L C : ConvexBody (E n)}
variable {μ ν : Measure (U n)} {w : ℝ}

private theorem span_le {u : U n} (hu : u ∈ μ.support) :
    Submodule.span ℝ {u.1} ≤ Submodule.span ℝ (Subtype.val '' μ.support) :=
  (Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.subset_span (mem_image_of_mem _ hu))

/-- A nonzero spherical measure has positive contact dimension. -/
theorem contactDimension_pos (hμ : μ ≠ 0) : 1 ≤ contactDimension μ := by
  obtain ⟨u, hu⟩ := Measure.nonempty_support hμ
  have hle := Submodule.finrank_mono (span_le hu)
  rwa [finrank_span_singleton (ne_zero_of_mem_unit_sphere u)] at hle

theorem contactDimension_le (μ : Measure (U n)) : contactDimension μ ≤ n := by
  have hle := (Submodule.span ℝ (Subtype.val '' μ.support)).finrank_le
  rwa [finrank_euclideanSpace_fin] at hle

/-- A line meets the unit sphere in an antipodal pair. -/
def OnContactLine (μ : Measure (U n)) : Prop :=
  ∃ u : U n, μ.support ⊆ {u, -u}

private theorem mem_line (u v : U n) :
    v.1 ∈ Submodule.span ℝ {u.1} ↔ v ∈ ({u, -u} : Set (U n)) := by
  rw [Submodule.mem_span_singleton, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨c, hc⟩
    have he : |c| = 1 := by
      have h := congrArg norm hc
      rwa [norm_smul, mem_sphere_zero_iff_norm.mp u.2,
        mem_sphere_zero_iff_norm.mp v.2, Real.norm_eq_abs, mul_one] at h
    rcases (abs_eq zero_le_one).mp he with rfl | rfl
    · exact Or.inl (Subtype.ext (hc.symm.trans (one_smul _ _)))
    · rw [neg_smul, one_smul] at hc
      exact Or.inr (Subtype.ext hc.symm)
  · rintro (rfl | rfl)
    · exact ⟨1, one_smul _ _⟩
    · exact ⟨-1, neg_one_smul _ _⟩

theorem contactDimension_one_iff (hμ : μ ≠ 0) :
    contactDimension μ = 1 ↔ OnContactLine μ := by
  constructor
  · intro h
    obtain ⟨u, hu⟩ := Measure.nonempty_support hμ
    have he := Submodule.eq_of_le_of_finrank_eq (span_le hu)
      ((finrank_span_singleton (K := ℝ) (ne_zero_of_mem_unit_sphere u)).trans h.symm)
    refine ⟨u, fun v hv => (mem_line u v).mp ?_⟩
    rw [he]
    exact Submodule.subset_span (mem_image_of_mem _ hv)
  · rintro ⟨u, hu⟩
    have hle : Submodule.span ℝ (Subtype.val '' μ.support) ≤ Submodule.span ℝ {u.1} := by
      apply Submodule.span_le.mpr
      rintro _ ⟨v, hv, rfl⟩
      exact (mem_line u v).mpr (hu hv)
    exact le_antisymm ((Submodule.finrank_mono hle).trans_eq
      (finrank_span_singleton (ne_zero_of_mem_unit_sphere u))) (contactDimension_pos hμ)

/-- A balanced nonzero measure supported on a line consists of two
antipodal atoms of the same strictly positive mass. -/
theorem OnContactLine.atoms [IsFiniteMeasure μ] (h : OnContactLine μ) (hμ : μ ≠ 0)
    (hb : (∫ u : U n, (u : E n) ∂μ) = 0) :
    ∃ u : U n, μ.support = {u, -u} ∧ 0 < μ {u} ∧ μ {u} = μ {-u} ∧
      μ = μ {u} • (Measure.dirac u + Measure.dirac (-u)) := by
  obtain ⟨u, hu⟩ := h
  have hm : ∀ᵐ v ∂μ, v ∈ ({u} ∪ {-u} : Set (U n)) := by
    filter_upwards [Measure.support_mem_ae (μ := μ)] with v hv
    simpa only [singleton_union] using hu hv
  have hsplit := (Measure.restrict_eq_self_of_ae_mem hm).symm
  rw [Measure.restrict_union (disjoint_singleton.mpr (ne_neg_of_mem_unit_sphere ℝ u))
    (measurableSet_singleton _)] at hsplit
  have hi : Integrable (fun v : U n => (v : E n)) μ :=
    continuous_subtype_val.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  have ha : μ {u} = μ {-u} := by
    rw [hsplit, integral_add_measure (hi.restrict) (hi.restrict),
      Measure.restrict_singleton, Measure.restrict_singleton,
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac] at hb
    change (μ {u}).toReal • u.1 + (μ {-u}).toReal • -u.1 = 0 at hb
    rw [smul_neg, ← sub_eq_add_neg, sub_eq_zero] at hb
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
      (smul_left_injective ℝ (ne_zero_of_mem_unit_sphere u) hb)
  rw [Measure.restrict_singleton, Measure.restrict_singleton, ← ha, ← smul_add] at hsplit
  have hp : 0 < μ {u} := pos_iff_ne_zero.mpr (fun hz => hμ (by simpa [hz] using hsplit))
  have hmem (v : U n) (hv : 0 < μ {v}) : v ∈ μ.support :=
    (Measure.mem_support_iff_forall v).mpr fun s hs =>
      hv.trans_le (measure_mono (singleton_subset_iff.mpr (mem_of_mem_nhds hs)))
  refine ⟨u, hu.antisymm ?_, hp, ha, hsplit⟩
  exact insert_subset (hmem u hp) (singleton_subset_iff.mpr (hmem (-u) (hp.trans_eq ha)))

namespace Competitor.Position

variable (h : Position P K L C) (hn : 0 < n) (G : Geometry) (hw : 1/2 < w) (hw' : w < 1)
  (hp : (G.data w).Minimizer w n P) (hdrop : (G.data w).D n < 1)
  (hc : Contacts K L C μ ν)

include h hn G hw hw' hp hdrop hc

/-- Both supports are nonempty and both dimensions lie between one and n. -/
theorem contact_dimensions :
    μ.support.Nonempty ∧ ν.support.Nonempty ∧
    contactDimension μ ∈ Icc 1 n ∧ contactDimension ν ∈ Icc 1 n := by
  obtain ⟨hμ, hν⟩ := h.contacts_nonzero hn G hw hw' hp hdrop hc hc.symm
  exact ⟨Measure.nonempty_support hμ, Measure.nonempty_support hν,
    ⟨contactDimension_pos hμ, contactDimension_le μ⟩,
    ⟨contactDimension_pos hν, contactDimension_le ν⟩⟩

/-- The fallback value n+1 cannot occur at a minimizing pair below one.
The two dimensions may be read in any centered maximum position. -/
theorem contactRank_eq_min :
    contactRank n P = min (contactDimension μ) (contactDimension ν) := by
  classical
  obtain ⟨_, _, hm, hn'⟩ := h.contact_dimensions hn G hw hw' hp hdrop hc
  have hle : contactRank n P ≤ min (contactDimension μ) (contactDimension ν) :=
    le_min (contactRank_le P hm.1 ⟨K, L, C, μ, ν, h, hc, hc.symm, Or.inl rfl⟩)
      (contactRank_le P hn'.1 ⟨K, L, C, μ, ν, h, hc, hc.symm, Or.inr rfl⟩)
  have hr : HasContactDimension P (contactRank n P) ∨ contactRank n P = n + 1 :=
    (Nat.find_spec (ranks P)).2
  have hbound := hle.trans ((min_le_left _ _).trans hm.2)
  obtain ⟨K', L', C', μ', ν', h', hc', _, hd⟩ := hr.resolve_right (by omega)
  obtain ⟨rfl, rfl⟩ := h.contacts_unique h' hn G hw hw' hp hc hc'
  refine le_antisymm hle ?_
  exact hd.elim (fun he => (min_le_left _ _).trans_eq he)
    (fun he => (min_le_right _ _).trans_eq he)

/-- Rank one means that one contact measure is supported on a line. -/
theorem contactRank_one_iff :
    contactRank n P = 1 ↔ OnContactLine μ ∨ OnContactLine ν := by
  obtain ⟨hμ, hν⟩ := h.contacts_nonzero hn G hw hw' hp hdrop hc hc.symm
  rw [h.contactRank_eq_min hn G hw hw' hp hdrop hc, ← contactDimension_one_iff hμ,
    ← contactDimension_one_iff hν]
  have h₁ := contactDimension_pos hμ
  have h₂ := contactDimension_pos hν
  omega

/-- In the line case of the geometric model one of the contact measures
is the sum of two equal point masses in opposite directions. -/
theorem line_atoms (hline : model.line n P) :
    ∃ (ρ : Measure (U n)) (u : U n), (ρ = μ ∨ ρ = ν) ∧
      ρ.support = {u, -u} ∧ 0 < ρ {u} ∧ ρ {u} = ρ {-u} ∧
      ρ = ρ {u} • (Measure.dirac u + Measure.dirac (-u)) := by
  have := hc.finite
  have := hc.symm.finite
  have hr := (contactRank_one P hn).mpr hline
  obtain ⟨hμ, hν⟩ := h.contacts_nonzero hn G hw hw' hp hdrop hc hc.symm
  rcases (h.contactRank_one_iff hn G hw hw' hp hdrop hc).mp hr with hm | hm
  · obtain ⟨u, hu⟩ := hm.atoms hμ hc.symm.balance
    exact ⟨μ, u, Or.inl rfl, hu⟩
  · obtain ⟨u, hu⟩ := hm.atoms hν hc.balance
    exact ⟨ν, u, Or.inr rfl, hu⟩

end Competitor.Position

/-- The rank bound for a minimizer needs no choice of position. -/
theorem contactRank_bounds (P : Bodies n) (hn : 0 < n) (G : Geometry)
    (hw : 1/2 < w) (hw' : w < 1) (hp : (G.data w).Minimizer w n P)
    (hdrop : (G.data w).D n < 1) : contactRank n P ∈ Icc 1 n := by
  obtain ⟨K, L, C, h⟩ := P.position hn hp.normalized
  obtain ⟨μ, ν, hc, _⟩ := h.contacts hn
  refine ⟨contactRank_pos P, ?_⟩
  rw [h.contactRank_eq_min hn G hw hw' hp hdrop hc]
  exact (min_le_left _ _).trans (contactDimension_le μ)

end Dar
