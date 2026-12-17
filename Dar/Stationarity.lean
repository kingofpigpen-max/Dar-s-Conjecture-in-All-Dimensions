module

public import Dar.Competitor
public import Dar.WulffContacts
public import Dar.AreaTest

@[expose] public section

/-!
# Contact identities for minimizing pairs

The measures are obtained from maximum position. Each identity follows
by varying an actual Wulff shape, with a new optimal translation allowed
at every parameter. The same measures work for every test, including all
singleton tests. The latter isolate the atoms of the surface area measures.
-/

open MeasureTheory Set Convex Filter Topology
open scoped Pointwise

namespace Dar.Competitor

variable {n : ℕ} {P : Bodies n} {K L C : ConvexBody (E n)}
variable {μ ν : Measure (U n)} {w : ℝ}

/-- A representation of the volumes in Euclidean coordinates in which
the intersection contains zero in its interior and has unit volume. -/
structure Position (P : Bodies n) (K L C : ConvexBody (E n)) : Prop where
  translates : ∃ a b : Space n, (K : Set (E n)) = WithLp.toLp 2 '' (a +ᵥ P.K) ∧
    (L : Set (E n)) = WithLp.toLp 2 '' (b +ᵥ P.L)
  left : volume.real (K : Set (E n)) = volume.real P.K
  right : volume.real (L : Set (E n)) = volume.real P.L
  sum : volume.real (↑(K + L) : Set (E n)) = P.volumes.sumVol
  inter : (C : Set (E n)) = (K : Set (E n)) ∩ (L : Set (E n))
  inside : (0 : E n) ∈ interior (C : Set (E n))
  unit : volume.real (C : Set (E n)) = 1
  maximum : ∀ z : E n, volume.real ((K : Set (E n)) ∩ (z +ᵥ (L : Set (E n)))) ≤ 1

theorem Position.contacts (h : Position P K L C) (hn : 0 < n) :
    ∃ μ ν : Measure (U n), Contacts K L C μ ν ∧ Contacts L K C ν μ := by
  obtain ⟨μ, ν, hs, hm, hn', ha, hb⟩ :=
    (maximum_iff_balanced_lp hn K L C h.inter h.inside).mp (by rw [h.unit]; exact h.maximum)
  exact ⟨μ, ν, ⟨h.inside, h.unit, hs, ha, hb, hn'⟩,
    h.inside, h.unit, hs.trans (add_comm _ _), hb, ha, hm⟩

theorem Contacts.finite (hc : Contacts K L C μ ν) : IsFiniteMeasure μ := by
  have : IsFiniteMeasure (area C) := isFiniteMeasure_lpSurfaceAreaMeasure 1 C
  exact isFiniteMeasure_of_le (area C) ((Measure.le_add_right le_rfl).trans_eq hc.split.symm)

theorem Contacts.variation_limit (hc : Contacts K L C μ ν) (hn : 0 < n)
    (hk : (0 : E n) ∈ interior (K : Set (E n)))
    (hl : (0 : E n) ∈ interior (L : Set (E n)))
    {f : U n → ℝ} (hf : Test f) :
    TestLimit n (volume.real (K : Set (E n))) (volume.real (L : Set (E n)))
      (volume.real (↑(K + L) : Set (E n))) (∫ u, f u ∂area K)
      (∫ u, f u ∂area (K + L)) (∫ u, f u ∂μ) := by
  have := hc.finite
  have : IsFiniteMeasure (area C) := isFiniteMeasure_lpSurfaceAreaMeasure 1 C
  have : IsFiniteMeasure ν :=
    isFiniteMeasure_of_le (area C) ((Measure.le_add_left le_rfl).trans_eq hc.split.symm)
  have : IsFiniteMeasure (area K) := isFiniteMeasure_lpSurfaceAreaMeasure 1 K
  have : IsFiniteMeasure (area (K+L)) := isFiniteMeasure_lpSurfaceAreaMeasure 1 (K+L)
  obtain ⟨g, hg, hlim⟩ := hf.approx
  exact ⟨_, _, _, hlim (area K), hlim (area (K+L)), hlim μ,
    fun i => wulff_variation hn hc hk hl (hg i)⟩

theorem Position.variations (h : Position P K L C) (hn : 0 < n)
    (hc : Contacts K L C μ ν) (hc' : Contacts L K C ν μ)
    {f : U n → ℝ} (hf : Test f) :
    TestLimit n (volume.real P.K) (volume.real P.L) P.volumes.sumVol (∫ u, f u ∂area K)
      (∫ u, f u ∂area (K + L)) (∫ u, f u ∂μ) ∧
    TestLimit n (volume.real P.L) (volume.real P.K) P.volumes.sumVol (∫ u, f u ∂area L)
      (∫ u, f u ∂area (K + L)) (∫ u, f u ∂ν) := by
  have hi := h.inside
  rw [h.inter, interior_inter] at hi
  have h₁ := hc.variation_limit hn hi.1 hi.2 hf
  have h₂ := hc'.variation_limit hn hi.2 hi.1 hf
  rw [add_comm L K] at h₂
  rw [h.left, h.right, h.sum] at h₁ h₂
  exact ⟨h₁,h₂⟩

/-- Both Euler–Lagrange identities, integrated against any nonnegative
continuous function or the indicator of a singleton. -/
theorem Position.euler_lagrange (h : Position P K L C) (hn : 0 < n)
    (G : Geometry) (hw : 1/2 < w) (hw' : w < 1) (hp : (G.data w).Minimizer w n P)
    (hc : Contacts K L C μ ν) (hc' : Contacts L K C ν μ)
    {f : U n → ℝ} (hf : Test f) :
    (∫ u, f u ∂area K) / (volume.real P.K / w) - (2*w-1) * (∫ u, f u ∂μ) =
      (∫ u, f u ∂area (K+L)) / P.volumes.sumVol ∧
    (∫ u, f u ∂area L) / (volume.real P.L / w) - (2*w-1) * (∫ u, f u ∂ν) =
      (∫ u, f u ∂area (K+L)) / P.volumes.sumVol := by
  obtain ⟨ha,hb⟩ := h.variations hn hc hc' hf
  have hA := P.posM.trans_le P.max_le.1
  have hB := P.posM.trans_le P.max_le.2
  exact ⟨G.stationary_limit hn hw hw' hp hA hB rfl ha,
    G.stationary_limit hn hw hw' hp hB hA (mul_comm _ _) hb⟩

end Dar.Competitor
