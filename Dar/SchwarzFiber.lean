module

public import Dar.Competitor
public import Mathlib.Topology.Semicontinuity.Basic
public import TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Basic

@[expose] public section

/-!
# Orthogonal fibers and their volume radii

The base space is the orthogonal complement of the subspace W along
which the sections are taken. The graph of all sections of a compact
set is compact. Outer regularity then gives upper semicontinuity of
the section volumes, including at the boundary of the projection.
-/

open MeasureTheory Set Metric Module Filter
open scoped Pointwise RealInnerProductSpace Topology ENNReal

namespace Dar.Schwarz

open Competitor

variable {n : ℕ}

/-- The W-section of X above x, translated into W. -/
def fiber (W : Submodule ℝ (E n)) (X : Set (E n)) (x : Wᗮ) : Set W :=
  {y | (x : E n) + (y : E n) ∈ X}

/-- Radius of the centered ball in W with the prescribed volume. -/
noncomputable def volumeRadius (W : Submodule ℝ (E n)) (A : Set W) : ℝ :=
  (volume.real A / volume.real (closedBall (0 : W) 1)) ^ (finrank ℝ W : ℝ)⁻¹

noncomputable def fiberRadius (W : Submodule ℝ (E n)) (X : Set (E n)) (x : Wᗮ) : ℝ :=
  volumeRadius W (fiber W X x)

variable (W : Submodule ℝ (E n))

theorem decompose (z : E n) :
    (Wᗮ.orthogonalProjectionOnto z : E n) + (W.orthogonalProjectionOnto z : E n) = z := by
  rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.coe_orthogonalProjectionOnto_apply,
    Submodule.starProjection_orthogonal_val, sub_add_cancel]

@[simp] theorem base_add (x : Wᗮ) (y : W) :
    Wᗮ.orthogonalProjectionOnto ((x : E n) + (y : E n)) = x := by
  rw [map_add,Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
    W.orthogonalProjectionOnto_orthogonal_apply_eq_zero y.property,add_zero]

@[simp] theorem vertical_add (x : Wᗮ) (y : W) :
    W.orthogonalProjectionOnto ((x : E n) + (y : E n)) = y := by
  rw [map_add,Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
    W.orthogonalProjectionOnto_apply_of_mem_orthogonal x.property,zero_add]

theorem mem_fiber (X : Set (E n)) (z : E n) :
    W.orthogonalProjectionOnto z ∈ fiber W X (Wᗮ.orthogonalProjectionOnto z) ↔ z ∈ X := by
  change (Wᗮ.orthogonalProjectionOnto z : E n) + (W.orthogonalProjectionOnto z : E n) ∈ X ↔ _
  rw [decompose]

theorem fiber_nonempty (X : Set (E n)) (x : Wᗮ) :
    (fiber W X x).Nonempty ↔ x ∈ Wᗮ.orthogonalProjectionOnto '' X := by
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨_,hy,base_add W x y⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨_,(mem_fiber W X z).mpr hz⟩

variable {X Y : Set (E n)}

theorem compact_graph (hX : IsCompact X) :
    IsCompact {p : Wᗮ × W | (p.1 : E n) + (p.2 : E n) ∈ X} := by
  let f := fun z => (Wᗮ.orthogonalProjectionOnto z, W.orthogonalProjectionOnto z)
  have he : {p : Wᗮ × W | (p.1 : E n) + (p.2 : E n) ∈ X} = f '' X := by
    ext p
    constructor
    · intro hp
      exact ⟨_,hp,Prod.ext (base_add W p.1 p.2) (vertical_add W p.1 p.2)⟩
    · rintro ⟨z,hz,rfl⟩
      exact (mem_fiber W X z).mpr hz
  rw [he]
  exact hX.image (Wᗮ.orthogonalProjectionOnto.continuous.prodMk
    W.orthogonalProjectionOnto.continuous)

theorem compact_fiber (hX : IsCompact X) (x : Wᗮ) : IsCompact (fiber W X x) := by
  have he : fiber W X x = Prod.snd ''
      ({p : Wᗮ × W | (p.1 : E n) + (p.2 : E n) ∈ X} ∩ Prod.fst ⁻¹' {x}) := by
    ext y
    constructor
    · intro hy
      exact ⟨(x,y),⟨hy,rfl⟩,rfl⟩
    · rintro ⟨⟨a,b⟩,⟨hp,hx⟩,rfl⟩
      obtain rfl : a = x := hx
      exact hp
  rw [he]
  exact ((compact_graph W hX).inter_right (isClosed_singleton.preimage continuous_fst)).image
    continuous_snd

/-- Upper semicontinuity as sets. An open set containing a fiber also
contains all nearby fibers. -/
theorem fiber_eventually_subset (hX : IsCompact X) (x : Wᗮ) {A : Set W}
    (ho : IsOpen A) (hs : fiber W X x ⊆ A) :
    ∀ᶠ z in 𝓝 x, fiber W X z ⊆ A := by
  let B := {p : Wᗮ × W | (p.1 : E n) + (p.2 : E n) ∈ X} ∩ Prod.snd ⁻¹' Aᶜ
  have hcl : IsClosed (Prod.fst '' B) :=
    (((compact_graph W hX).inter_right (ho.isClosed_compl.preimage continuous_snd)).image
      continuous_fst).isClosed
  have hx : x ∉ Prod.fst '' B := by
    rintro ⟨⟨z,y⟩,⟨hz,hy⟩,rfl⟩
    exact hy (hs hz)
  filter_upwards [hcl.isOpen_compl.mem_nhds hx] with z hz
  intro y hy
  by_contra h
  exact hz ⟨(z,y),⟨hy,h⟩,rfl⟩

theorem upperSemicontinuous_fiber_volume (hX : IsCompact X) :
    UpperSemicontinuous (fun x : Wᗮ => volume.real (fiber W X x)) := by
  intro x b hb
  have hp : 0 < b := measureReal_nonneg.trans_lt hb
  have hlt : volume (fiber W X x) < ENNReal.ofReal b := by
    rw [← ENNReal.ofReal_toReal (compact_fiber W hX x).measure_lt_top.ne]
    exact ENNReal.ofReal_lt_ofReal_iff hp |>.mpr hb
  obtain ⟨A,hs,ho,hm⟩ := (fiber W X x).exists_isOpen_lt_of_lt _ hlt
  filter_upwards [fiber_eventually_subset W hX x ho hs] with z hz
  have h := (measure_mono hz).trans_lt hm
  exact (ENNReal.toReal_lt_toReal h.ne_top ENNReal.ofReal_ne_top).mpr h |>.trans_eq
    (ENNReal.toReal_ofReal hp.le)

end Dar.Schwarz
