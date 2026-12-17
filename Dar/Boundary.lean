module

public import Dar.Competitor
public import PaperLib.Geometry.Convex.HausdorffBoundary

@[expose] public section

/-!
# Boundary points and outer normals

We keep the base point of each outer normal. This allows variations
to distinguish points in a common supporting face.
-/

open MeasureTheory Set Metric ConvexBody Convex TauCeti Filter Topology
open scoped RealInnerProductSpace Pointwise ENNReal

namespace Dar.Boundary
open Competitor

variable {n : ℕ} [NeZero n] {K L : ConvexBody (E n)}


noncomputable def surf (K : ConvexBody (E n)) : Measure (E n) :=
  (μHE[n - 1] : Measure (E n)).restrict (frontier (K : Set (E n)))

theorem exists_direction (K : ConvexBody (E n)) (x : E n) :
    ∃ u : U n, (interior (K : Set (E n))).Nonempty → x ∈ frontier (K : Set (E n)) →
      K.IsOuterNormal x u.val := by
  by_cases h : (interior (K : Set (E n))).Nonempty ∧ x ∈ frontier (K : Set (E n))
  · obtain ⟨u,hu⟩ := K.exists_isOuterNormal h.1 h.2
    exact ⟨⟨u,mem_sphere_zero_iff_norm.mpr hu.norm_eq_one⟩,fun _ _ => hu⟩
  · obtain ⟨u,hu⟩ := (NormedSpace.sphere_nonempty.mpr zero_le_one : (sphere (0 : E n) 1).Nonempty)
    exact ⟨⟨u,hu⟩,fun a b => (h ⟨a,b⟩).elim⟩

noncomputable def normal (K : ConvexBody (E n)) (x : E n) : U n :=
  (exists_direction K x).choose

theorem normal_spec (hK : (interior (K : Set (E n))).Nonempty) {x : E n}
    (hx : x ∈ frontier (K : Set (E n))) : K.IsOuterNormal x (normal K x).val :=
  (exists_direction K x).choose_spec hK hx

noncomputable def joint (K : ConvexBody (E n)) : Measure (U n × E n) :=
  (surf K).map (fun x => (normal K x,x))

omit [NeZero n] in
theorem ae_frontier (K : ConvexBody (E n)) :
    ∀ᵐ x ∂surf K, x ∈ frontier (K : Set (E n)) :=
  ae_restrict_mem isClosed_frontier.measurableSet

end Dar.Boundary
