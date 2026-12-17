module

public import Dar.PrismWindow
public import Dar.PrismSlab
import PaperLib.Geometry.Convex.StarBody

@[expose] public section

/-!
# Product coordinates adapted to the contact line

Rotate one of the contact normals into the first coordinate axis and
separate that coordinate from the remaining ones. Both maps preserve
Lebesgue measure. In the new coordinates the slab inequality is the
optimality of an interval of heights of fixed length.
-/

open MeasureTheory Set
open scoped Pointwise RealInnerProductSpace

namespace Dar.Prism
open Competitor Division

variable {j : ℕ} {P : Bodies (j+1)} {w : ℝ}

private noncomputable def split : Space (j + 1) ≃L[ℝ] ℝ × Space j :=
  LinearEquiv.toContinuousLinearEquiv
    { toEquiv := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j+1) => ℝ) 0).toEquiv
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- Volume-preserving product coordinates with the prescribed height. -/
theorem coordinates (u : U (j+1)) : ∃ e : E (j+1) ≃L[ℝ] ℝ × Space j,
    MeasurePreserving e volume volume ∧ ∀ x, (e x).1 = ⟪x, u.1⟫ := by
  let v : E (j+1) := EuclideanSpace.single 0 1
  have he : ‖u.1‖ = ‖v‖ := by
    rw [mem_sphere_zero_iff_norm.mp u.2]
    simp [v]
  obtain ⟨T, hT⟩ := Convex.exists_linearIsometryEquiv_apply_eq he
  let p : E (j+1) ≃L[ℝ] Space (j+1) := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (j+1) => ℝ)
  have hp : MeasurePreserving p volume volume := PiLp.volume_preserving_ofLp (Fin (j+1))
  have hs : MeasurePreserving (split (j := j)) volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (j+1) => ℝ) 0
  refine ⟨(T.toContinuousLinearEquiv.trans p).trans split, hs.comp (hp.comp T.measurePreserving), ?_⟩
  intro x
  change (T x).ofLp 0 = _
  rw [← T.inner_map_map, hT]
  simp [v, EuclideanSpace.inner_single_right]

private theorem image_volume {e : E (j+1) ≃L[ℝ] ℝ × Space j}
    (he : MeasurePreserving e volume volume) (A : Set (E (j+1))) :
    volume.real (e '' A) = volume.real A := by
  have hv := he.measure_preimage_emb e.toHomeomorph.toMeasurableEquiv.measurableEmbedding (e '' A)
  rw [Set.preimage_image_eq _ e.injective] at hv
  exact congrArg ENNReal.toReal hv.symm

private theorem image_inside {A : Set (E (j+1))} (e : E (j+1) ≃L[ℝ] ℝ × Space j)
    (hi : 0 ∈ interior A) : 0 ∈ interior (e '' A) := by
  change 0 ∈ interior (e.toHomeomorph '' A)
  rw [← e.toHomeomorph.image_interior]
  exact ⟨0, hi, map_zero e⟩

private theorem window_of_first {K L C : ConvexBody (E (j+1))} {μ ν : Measure (U (j+1))}
    (hc : Contacts K L C μ ν)
    (hi : (C : Set (E (j+1))) = (K : Set (E (j+1))) ∩ (L : Set (E (j+1))))
    (hv : (volume.real (K : Set (E (j+1))) = volume.real P.K ∧
      volume.real (L : Set (E (j+1))) = volume.real P.L) ∨
      (volume.real (K : Set (E (j+1))) = volume.real P.L ∧
      volume.real (L : Set (E (j+1))) = volume.real P.K))
    (hs : volume.real (↑(K+L) : Set (E (j+1))) = P.volumes.sumVol)
    (hline : OnContactLine μ) : Nonempty (Window P) := by
  obtain ⟨u, hu⟩ := hline
  obtain ⟨a,b,hab,hwidth,hC,hbound⟩ := slab_of_contacts (Nat.succ_pos j) hc hi hu
  obtain ⟨e,he,hfirst⟩ := coordinates u
  have hi' := hc.inside
  rw [hi, interior_inter] at hi'
  have hW (s t : ℝ) :
      W (e '' (L : Set (E (j+1)))) s t = e '' ((L : Set (E (j+1))) ∩ band u s t) := by
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, ht⟩
      refine ⟨x, ⟨hx, ?_⟩, rfl⟩
      change ⟪x,u.1⟫ ∈ Icc s t
      rw [← hfirst]
      exact ht
    · rintro ⟨x, ⟨hx, ht⟩, rfl⟩
      refine ⟨mem_image_of_mem _ hx, ?_⟩
      change (e x).1 ∈ Icc s t
      rw [hfirst]
      exact ht
  refine ⟨⟨e '' (K : Set (E (j+1))), e '' (L : Set (E (j+1))), a, b, hab,
    K.isCompact.image e.continuous, L.isCompact.image e.continuous,
    K.convex.linear_image e.toLinearEquiv.toLinearMap,
    L.convex.linear_image e.toLinearEquiv.toLinearMap, image_inside e hi'.1,
    image_inside e hi'.2, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [image_volume he, image_volume he]
    exact hv
  · rw [← image_add e, image_volume he, ← ConvexBody.coe_add]
    exact hs
  · rintro _ ⟨x, hx, rfl⟩
    rw [hfirst]
    exact hwidth hx
  · rw [hW, ← hC, ← Set.image_inter e.injective, hi]
  · rw [hW, ← hC, image_volume he, hc.unit]
  · intro t
    rw [hW, image_volume he]
    exact hbound t

/-- Every minimizing pair in the line case admits a maximal window in
product coordinates. The first factor is chosen along the contact line. -/
theorem window (hw : 1/2 < w) (hw' : w < 1)
    (hp : (model.data w).Minimizer w (j+1) P) (hd : (model.data w).D (j+1) < 1)
    (hl : model.line (j+1) P) : Nonempty (Window P) := by
  obtain ⟨K,L,C,pos⟩ := P.position (Nat.succ_pos j) hp.normalized
  obtain ⟨μ,ν,hc,hc'⟩ := pos.contacts (Nat.succ_pos j)
  have hr := (contactRank_one P (Nat.succ_pos j)).mpr hl
  rcases (pos.contactRank_one_iff (Nat.succ_pos j) model hw hw' hp hd hc).mp hr with h | h
  · exact window_of_first hc pos.inter (Or.inl ⟨pos.left, pos.right⟩) pos.sum h
  · exact window_of_first hc' (pos.inter.trans (inter_comm _ _)) (Or.inr ⟨pos.right, pos.left⟩)
      (by rw [add_comm L K]; exact pos.sum) h

end Dar.Prism
