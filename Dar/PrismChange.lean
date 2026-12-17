module

public import Dar.PrismMeasure
public import Dar.WedgePolynomial

@[expose] public section

/-!
# Tangential displacements of vertical prisms

Extend a displacement of a graph by constancy on vertical lines.
Its Jacobian on the prism agrees with the ambient determinant at
the foot point if the displacement differential is tangential.
-/

open Set ConvexBody Filter Topology MeasureTheory
open scoped RealInnerProductSpace Pointwise NNReal ENNReal
namespace Dar.Boundary.Chart
open Competitor

variable {n : ℕ} {K L : ConvexBody (E n)} {e : U n} {S : Set (E n)}
  {δ : ℝ} {P : E n → E n}

noncomputable def extend (e : U n) (S : Set (E n)) (P : E n → E n) (z : E n) :=
  z + P (footPoint e S z)

theorem Upper.extend_eq (h : Upper K e S) {x : E n} (hx : x ∈ S) (r : ℝ) :
    extend e S P (x+r • e.val) = x+P x+r • e.val := by
  rw [extend,h.foot_eq hx]
  abel

theorem Upper.extend_image (h : Upper K e S) :
    extend e S P '' prism e S = prism e ((fun x => x+P x) '' S) := by
  ext z
  constructor
  · rintro ⟨_,⟨x,hx,r,hr,rfl⟩,rfl⟩
    exact ⟨x+P x,⟨x,hx,rfl⟩,r,hr,(h.extend_eq hx r).symm⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,r,hr,rfl⟩
    exact ⟨x+r • e.val,⟨x,hx,r,hr,rfl⟩,h.extend_eq hx r⟩

theorem Upper.extend_inj (h : Upper K e S) (hL : Upper L e ((fun x => x+P x) '' S))
    (hi : InjOn (fun x => x+P x) S) : InjOn (extend e S P) (prism e S) := by
  rintro _ ⟨x,hx,r,_,rfl⟩ _ ⟨y,hy,t,_,rfl⟩ he
  rw [h.extend_eq hx,h.extend_eq hy] at he
  obtain ⟨hxy,rfl⟩ := hL.prism_eq ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩ he
  rw [hi hx hy hxy]

theorem tangent_det {u : U n} (e : U n) {D : E n →L[ℝ] E n}
    (hd : ∀ v, ⟪u.val,D v⟫ = 0) :
    (ContinuousLinearMap.id ℝ _ + D.comp (tangent e u)).det =
      (ContinuousLinearMap.id ℝ _ + D).det := by
  have h : (tangent e u).toLinearMap ∘ₗ D.toLinearMap = D.toLinearMap := by
    ext v
    exact congrArg (fun z : E n => z _) (tangent_fixed e (hd v))
  have hh := Wedge.cyclic_det D.toLinearMap (tangent e u).toLinearMap 1
  rw [one_smul,one_smul,h] at hh
  exact hh

variable [NeZero n]

theorem Steep.change (h : Steep K e S δ) (hδ : 0 < δ) (hs : MeasurableSet S)
    (hn : 2 ≤ n) (hi : (interior (K : Set (E n))).Nonempty) (hr : Regular K)
    {D : E n → E n →L[ℝ] E n} {c : ℝ≥0}
    (hL : Upper L e ((fun x => x+P x) '' S))
    (hp : InjOn (fun x => x+P x) S) (hl : LipschitzOnWith c P S)
    (hm : Measurable (fun x => (ContinuousLinearMap.id ℝ _ + D x).det))
    (hd : ∀ᵐ x ∂surf K, x ∈ S → HasFDerivAt P (D x) x ∧
      ∀ v, ⟪(normal K x).val,D x v⟫ = 0) :
    volume (prism e ((fun x => x+P x) '' S)) =
      ∫⁻ x in S, ENNReal.ofReal ⟪(normal K x).val,e.val⟫ *
        ENNReal.ofReal |(ContinuousLinearMap.id ℝ _ + D x).det| ∂surf K := by
  have hu := h.upper hδ
  have hs' := hu.prism_measurable hs
  let G := fun z => ContinuousLinearMap.id ℝ (E n) +
    (D (footPoint e S z)).comp (tangent e (normal K (footPoint e S z)))
  have hm' : MapsTo (footPoint e S) (prism e S) S := fun _ hz => (foot_spec (prism_subset hz)).1
  have hl' := LipschitzWith.id.lipschitzOnWith.add (hl.comp ((h.lip hδ).mono prism_subset) hm')
  have hd' := h.foot_ae hδ hs hn hi hr hd
  have hg : ∀ᵐ z ∂volume.restrict (prism e S),
      HasFDerivWithinAt (extend e S P) (G z) (prism e S) z := by
    filter_upwards [ae_restrict_mem hs',hd'] with z hz hh
    exact (hasFDerivWithinAt_id (𝕜 := ℝ) _ _).add ((hh (hm' hz)).1.comp_hasFDerivWithinAt z
      ((h.deriv hδ hi hr (prism_subset hz)).mono prism_subset))
  rw [← hu.extend_image, measure_jacobian hs' (hu.extend_inj hL hp) hl' hg]
  have hm'' : Measurable (fun x => ENNReal.ofReal |(ContinuousLinearMap.id ℝ (E n) + D x).det|) :=
    (continuous_abs.measurable.comp hm).ennreal_ofReal
  rw [← h.foot_integral hδ hs hn hi hr hm'']
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hs',hd'] with z hz hh
  dsimp only [G]
  rw [tangent_det e (hh (hm' hz)).2]

end Dar.Boundary.Chart
