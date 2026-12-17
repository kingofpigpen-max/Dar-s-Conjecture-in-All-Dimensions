module

public import Dar.BoundaryPiece
public import Dar.Grid

@[expose] public section

/-!
# Local first variation for a convergent sequence of bodies

Each cut is reproduced with the same volume fraction. The normalized
volume ratios are unchanged. The two new faces contribute opposite
displacements with the same area, so their contributions cancel.
-/

open MeasureTheory Set Metric ConvexBody Convex TauCeti Filter Topology
open scoped RealInnerProductSpace Pointwise ENNReal

namespace Dar.Boundary
open Competitor

variable {n : ℕ} [NeZero n] {K L : ConvexBody (E n)}

open Cut Perturbed
variable {W : ConvexBody (E n)} {δ : ℝ} {f : U n × E n → ℝ}


omit [NeZero n] in
private theorem ratio_cap (hK : (interior (K : Set (E n))).Nonempty)
    (hW : (interior (W : Set (E n))).Nonempty) (u : U n) (p : Ioo (0 : ℝ) 1) :
    v (capBody hW u p) / v (capBody hK u p) = v W / v K := by
  rw [v,v,volume_capBody,volume_capBody,Real.mul_rpow p.property.1.le measureReal_nonneg,
    Real.mul_rpow p.property.1.le measureReal_nonneg,
    mul_div_mul_left _ _ (Real.rpow_pos_of_pos p.property.1 _).ne']
  rfl

omit [NeZero n] in
private theorem support_bottom (hK : (interior (K : Set (E n))).Nonempty)
    (u : U n) (p : Ioo (0 : ℝ) 1) :
    h (capBody hK (-u) ⟨1-p.val,Ioo.one_sub_mem p.property⟩) u = capHeight hK u p := by
  simpa only [neg_neg,capHeight_neg] using
    h_capBody_neg hK (-u) ⟨1-p.val,Ioo.one_sub_mem p.property⟩

theorem combine_pieces (hn : 2 ≤ n)
    (hK : (interior (K : Set (E n))).Nonempty) (hW : (interior (W : Set (E n))).Nonempty)
    (u : U n) (p : Ioo (0 : ℝ) 1)
    (hupper : LocalBound (capBody hK u p) (capBody hW u p) δ)
    (hlower : LocalBound (capBody hK (-u) ⟨1-p.val,Ioo.one_sub_mem p.property⟩)
      (capBody hW (-u) ⟨1-p.val,Ioo.one_sub_mem p.property⟩) δ) : LocalBound K W δ := by
  intro f hf hm
  let q : Ioo (0 : ℝ) 1 := ⟨1-p.val,Ioo.one_sub_mem p.property⟩
  let A := capBody hK (-u) q
  let B := capBody hK u p
  have he : inherited A u + inherited B (-u) = joint K := split_joint hn hK u p
  have h₁ : inherited A u ≤ joint K := (Measure.le_add_right le_rfl).trans_eq he
  have h₂ : inherited B (-u) ≤ joint K := (Measure.le_add_left le_rfl).trans_eq he
  obtain ⟨_,hs,hs',ha,_⟩ := old_cap hK u p
  have hA := piece_bound hn (interior_capBody hK (-u) q) u
    (show (capBody hW (-u) q : Set (E n)) ⊆ W from fun _ hy => hy.1) h₁ hs hlower hf hm
  have hB := piece_bound hn (interior_capBody hK u p) (-u)
    (show (capBody hW u p : Set (E n)) ⊆ W from fun _ hy => hy.1) h₂ hs' hupper hf hm
  have hra : (areaMeasure (n-1) A).real {u} = (areaMeasure (n-1) B).real {-u} :=
    congrArg ENNReal.toReal ha
  rw [ratio_cap,volume_capBody,support_bottom,support_bottom,hra] at hA
  rw [ratio_cap,volume_capBody,h_capBody_neg,h_capBody_neg] at hB
  rw [← he,integral_add_measure (hf.mono_measure h₁) (hf.mono_measure h₂)]
  dsimp only [A,B,q] at hA hB ⊢
  linarith only [hA,hB]

theorem local_transport (hn : 2 ≤ n) (hδ : 0 < δ)
    (hK : (interior (K : Set (E n))).Nonempty) {Y : ℕ → ConvexBody (E n)}
    (hY : ∀ i, (interior (Y i : Set (E n))).Nonempty)
    (hy : Tendsto Y atTop (𝓝 K)) : ∀ᶠ i in atTop, LocalBound K (Y i) δ := by
  let P : ConvexBody (E n) → Prop := fun X => ∀ F : ℕ → ConvexBody (E n),
    (∀ i, (interior (F i : Set (E n))).Nonempty) → Tendsto F atTop (𝓝 X) →
      ∀ᶠ i in atTop, LocalBound X (F i) δ
  suffices P K from this Y hY hy
  refine grid_induction P (half_pos hδ) ?_ ?_ K hK
  · intro X hX hd F _ ht
    filter_upwards [Metric.tendsto_nhds.mp ht _ (half_pos hδ)] with i hi
    exact local_small hn hX hd hi
  · intro X hX u p h₁ h₂ F hF ht
    let q : Ioo (0 : ℝ) 1 := ⟨1-p.val,Ioo.one_sub_mem p.property⟩
    have ha := h₁ _ (fun i => interior_capBody (hF i) u p) (tendsto_capBody hF hX ht u p)
    have hb := h₂ _ (fun i => interior_capBody (hF i) (-u) q) (tendsto_capBody hF hX ht (-u) q)
    filter_upwards [ha,hb] with i hi hj
    exact combine_pieces hn hX (hF i) u p hi hj

theorem unit_transport (hn : 2 ≤ n) (hδ : 0 < δ)
    (hK : (interior (K : Set (E n))).Nonempty) (hvol : volume.real (K : Set (E n)) = 1)
    {Y : ℕ → ConvexBody (E n)} (hY : ∀ i, (interior (Y i : Set (E n))).Nonempty)
    (hy : Tendsto Y atTop (𝓝 K)) :
    ∀ᶠ i in atTop, ∀ g : U n × E n → ℝ, Integrable g (joint K) → Major K (Y i) δ g →
      (n:ℝ) * (v (Y i) - 1) ≤ ∫ z, g z ∂joint K := by
  have hv : v K = 1 := by simp [v,hvol]
  filter_upwards [local_transport hn hδ hK hY hy] with i hi
  exact fun g hg hm => by simpa only [hvol,mul_one,hv,div_one] using hi g hg hm

end Dar.Boundary
