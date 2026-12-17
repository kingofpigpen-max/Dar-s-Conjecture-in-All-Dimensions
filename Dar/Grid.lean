module

public import Dar.CapLimit
import TauCeti.Analysis.Convex.Measure

@[expose] public section

/-!
# Subdivision by hyperplanes

A finite cover by balls controls the depth of the subdivision. Whenever
two points are sufficiently far apart, their perpendicular bisector
removes at least one ball from the cover on each side. The cut can be
recorded by its normal and volume fraction, which also specify the cut
on any nearby body.
-/

open MeasureTheory Set Metric Filter Topology ConvexBody TopologicalSpace
open scoped RealInnerProductSpace Pointwise

namespace Dar.Boundary
open Competitor

variable {n : ℕ} {C : ConvexBody (E n)}

/-- Each plane strictly between the two supporting planes is a
quantile plane. -/
theorem exists_fraction (hC : (interior (C : Set (E n))).Nonempty)
    (u : U n) {s : ℝ} (h₁ : s < h C u) (h₂ : -s < h C (-u)) :
    ∃ p : Ioo (0 : ℝ) 1, capHeight hC u p = s := by
  have hp := cap_volume_pos hC h₁
  have hm := cap_volume_pos hC h₂
  have ht := volume_capSet_add_neg C u s
  have hv : 0 < volume.real (C : Set (E n)) := by linarith
  refine ⟨⟨volume.real (capSet C u s) / volume.real (C : Set (E n)),
    div_pos hp hv, (div_lt_one hv).mpr (by linarith)⟩, ?_⟩
  exact capHeight_eq hC u _ (div_mul_cancel₀ _ hv.ne').symm

private theorem bisect (hC : (interior (C : Set (E n))).Nonempty)
    {η : ℝ} (hη : 0 < η) {x y : E n} (hx : x ∈ C) (hy : y ∈ C)
    (hd : η < dist x y) :
    ∃ (u : U n) (p : Ioo (0 : ℝ) 1),
      (∀ z ∈ capBody hC u p, η/2 < dist z y) ∧
      (∀ z ∈ capBody hC (-u) ⟨1-p.val, Ioo.one_sub_mem p.property⟩, η/2 < dist z x) := by
  rw [dist_eq_norm] at hd
  have hn := hη.trans hd
  let u : U n := ⟨‖x-y‖⁻¹ • (x-y),
    mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := ℝ) (norm_pos_iff.mp hn))⟩
  have he : ⟪x, u.val⟫ - ⟪y, u.val⟫ = ‖x-y‖ := by
    rw [←inner_sub_left]
    change ⟪x-y, ‖x-y‖⁻¹ • (x-y)⟫ = _
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, inv_mul_cancel_left₀ hn.ne']
  let s := (⟪x, u.val⟫ + ⟪y, u.val⟫) / 2
  have h₁ : s < h C u := by
    apply lt_of_lt_of_le _ (C.inner_le_innerSupportFun u.val hx)
    unfold s
    linarith
  have h₂ : -s < h C (-u) := by
    apply lt_of_lt_of_le _ (C.inner_le_innerSupportFun (-u.val) hy)
    rw [inner_neg_right]
    unfold s
    linarith
  obtain ⟨p, hp⟩ := exists_fraction hC u h₁ h₂
  have hdist (a b : E n) : ⟪a, u.val⟫ - ⟪b, u.val⟫ ≤ dist a b := by
    rw [←inner_sub_left, dist_eq_norm]
    simpa only [mem_sphere_zero_iff_norm.mp u.property, mul_one] using
      real_inner_le_norm (a-b) u.val
  refine ⟨u, p, ?_, ?_⟩
  · intro z hz
    have h : capHeight hC u p ≤ ⟪z, u.val⟫ := hz.2
    rw [hp] at h
    unfold s at h
    linarith only [h, hdist z y, he, hd]
  · intro z hz
    have h : capHeight hC (-u) ⟨1-p.val, Ioo.one_sub_mem p.property⟩ ≤ ⟪z, -u.val⟫ := hz.2
    rw [capHeight_neg, hp, inner_neg_right] at h
    unfold s at h
    rw [dist_comm]
    linarith only [h, hdist x z, he, hd]

/-- Propagate a property from bodies of diameter at most η by a
finite succession of cuts of prescribed relative volume. -/
theorem grid_induction (P : ConvexBody (E n) → Prop) {η : ℝ} (hη : 0 < η)
    (hsmall : ∀ C : ConvexBody (E n), (interior (C : Set (E n))).Nonempty →
      Metric.diam (C : Set (E n)) ≤ η → P C)
    (hsplit : ∀ (C : ConvexBody (E n)) (hC : (interior (C : Set (E n))).Nonempty)
      (u : U n) (p : Ioo (0 : ℝ) 1), P (capBody hC u p) →
      P (capBody hC (-u) ⟨1-p.val, Ioo.one_sub_mem p.property⟩) → P C)
    (C : ConvexBody (E n)) (hC : (interior (C : Set (E n))).Nonempty) : P C := by
  classical
  suffices H : ∀ (s : Finset (E n)) (A : ConvexBody (E n)),
      (interior (A : Set (E n))).Nonempty →
      (∀ x ∈ A, ∃ a ∈ s, dist x a < η/4) → P A by
    obtain ⟨s, _, hs, he⟩ := C.isCompact.finite_cover_balls (show 0 < η/4 by positivity)
    refine H hs.toFinset C hC fun x hx => ?_
    obtain ⟨a, ha, hd⟩ := mem_iUnion₂.mp (he hx)
    exact ⟨a, hs.mem_toFinset.mpr ha, hd⟩
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro A hi hcov
    by_cases hd : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ η
    · exact hsmall A hi (diam_le_of_forall_dist_le hη.le hd)
    push Not at hd
    obtain ⟨x, hx, y, hy, hxy⟩ := hd
    obtain ⟨u, p, h₁, h₂⟩ := bisect hi hη hx hy hxy
    have step (D : ConvexBody (E n)) (hD : (interior (D : Set (E n))).Nonempty)
        (hle : D ≤ A) (w : E n) (hw : w ∈ A) (hsep : ∀ z ∈ D, η/2 < dist z w) : P D := by
      obtain ⟨b, hb, hb'⟩ := hcov w hw
      refine ih _ (Finset.erase_ssubset hb) D hD fun z hz => ?_
      obtain ⟨a, ha, ha'⟩ := hcov z (hle hz)
      have hne : a ≠ b := by
        rintro rfl
        linarith only [ha', hb', hsep z hz, dist_triangle_right z w a]
      exact ⟨a, Finset.mem_erase.mpr ⟨hne, ha⟩, ha'⟩
    exact hsplit A hi u p
      (step _ (interior_capBody _ _ _) (fun _ hz => hz.1) y hy h₁)
      (step _ (interior_capBody _ _ _) (fun _ hz => hz.1) x hx h₂)

section Limits

variable {X Y A B : ConvexBody (E n)} {u : U n} {p : Ioo (0 : ℝ) 1}
  {F G : ℕ → ConvexBody (E n)} {v : ℕ → U n} {q : ℕ → Ioo (0 : ℝ) 1}

private theorem support_limit (hf : Tendsto F atTop (𝓝 X))
    (hv : Tendsto v atTop (𝓝 u)) :
    Tendsto (fun i => h (F i) (v i)) atTop (𝓝 (h X u)) := by
  have ht : Tendsto (fun i => h X (v i)) atTop (𝓝 (h X u)) :=
    ((Convex.continuous_innerSupportFun_sphere X).tendsto u).comp hv
  have h₀ : Tendsto (fun i => h (F i) (v i) - h X (v i)) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero, Real.norm_eq_abs]
    apply squeeze_zero' (Eventually.of_forall fun i => abs_nonneg _)
      (Eventually.of_forall fun i => abs_innerSupportFun_sphere_sub_le_dist (F i) X (v i))
    exact tendsto_iff_dist_tendsto_zero.mp hf
  simpa only [sub_add_cancel, zero_add] using h₀.add ht

private theorem subset_limit (hf : Tendsto F atTop (𝓝 X))
    (hg : Tendsto G atTop (𝓝 Y)) (hsub : ∀ i, F i ≤ G i) : X ≤ Y := by
  apply le_iff_forall_innerSupportFun_sphere_le.mpr
  intro u
  exact le_of_tendsto_of_tendsto' (support_limit hf (tendsto_const_nhds (x := u)))
    (support_limit hg (tendsto_const_nhds (x := u)))
    (fun i => le_iff_forall_innerSupportFun_sphere_le.mp (hsub i) u)

/-- A limit pair of caps is determined by the two volumes and the
separation inequality. No continuity of the cutting height is needed. -/
private theorem cap_determined (hX : (interior (X : Set (E n))).Nonempty)
    (ha : A ≤ X) (hb : B ≤ X)
    (hva : volume.real (A : Set (E n)) = p.val * volume.real (X : Set (E n)))
    (hvb : volume.real (B : Set (E n)) = (1-p.val) * volume.real (X : Set (E n)))
    (hsep : h A (-u) + h B u ≤ 0) : A = capBody hX u p := by
  have hsub : (B : Set (E n)) ⊆ capSet X (-u) (-h B u) := by
    intro x hx
    refine ⟨hb hx, ?_⟩
    change -h B u ≤ ⟪x, -u.val⟫
    rw [inner_neg_right]
    exact neg_le_neg (B.inner_le_innerSupportFun _ hx)
  have hle : capHeight hX u p ≤ h B u := by
    by_contra! hlt
    have hvol := (lt_capHeight_iff hX u p).mp hlt
    linarith only [hvol, volume_capSet_add_neg X u (h B u), hvb,
      measureReal_mono hsub (isCompact_capSet _ _ _).measure_lt_top.ne (μ := volume)]
  have hax : (A : Set (E n)) ⊆ (capBody hX u p : Set (E n)) := by
    intro x hx
    refine ⟨ha hx, ?_⟩
    have h' : ⟪x, -u.val⟫ ≤ h A (-u) := A.inner_le_innerSupportFun _ hx
    rw [inner_neg_right] at h'
    linarith only [hle, hsep, h']
  have hi : (interior (A : Set (E n))).Nonempty := by
    by_contra! he
    have hz : volume (A : Set (E n)) = 0 :=
      A.convex.addHaar_eq_zero_iff_interior_eq_empty.mpr he
    have hv : 0 < volume.real (X : Set (E n)) := ENNReal.toReal_pos
      (Measure.measure_pos_of_nonempty_interior volume hX).ne' X.isCompact.measure_lt_top.ne
    have hpos := mul_pos p.property.1 hv
    rw [←hva, Measure.real, hz] at hpos
    simp at hpos
  exact ConvexBody.ext (PaperLib.Convex.eq_of_subset_of_volume_real_le
    A.isClosed (capBody hX u p).convex hi hax (capBody hX u p).isCompact.isBounded
    ((volume_capBody hX u p).trans hva.symm).le)

private theorem cap_separated (hC : (interior (C : Set (E n))).Nonempty)
    (u : U n) (p : Ioo (0 : ℝ) 1) :
    h (capBody hC u p) (-u) +
      h (capBody hC (-u) ⟨1-p.val, Ioo.one_sub_mem p.property⟩) u ≤ 0 := by
  have ha : h (capBody hC u p) (-u) ≤ -capHeight hC u p := by
    apply innerSupportFun_le_iff.mpr
    intro x hx
    change ⟪x,-u.val⟫ ≤ _
    rw [inner_neg_right]
    exact neg_le_neg hx.2
  have hb : h (capBody hC (-u) ⟨1-p.val, Ioo.one_sub_mem p.property⟩) u ≤ capHeight hC u p := by
    apply innerSupportFun_le_iff.mpr
    intro x hx
    have h : capHeight hC (-u) ⟨1-p.val, Ioo.one_sub_mem p.property⟩ ≤ ⟪x,-u.val⟫ := hx.2
    rwa [capHeight_neg, inner_neg_right, neg_le_neg_iff] at h
  exact (add_le_add ha hb).trans_eq (neg_add_cancel _)

private theorem limit_cap_pair
    (hF : ∀ i, (interior (F i : Set (E n))).Nonempty)
    (hX : (interior (X : Set (E n))).Nonempty)
    (hf : Tendsto F atTop (𝓝 X)) (hv : Tendsto v atTop (𝓝 u)) (hq : Tendsto q atTop (𝓝 p))
    (ha : Tendsto (fun i => capBody (hF i) (v i) (q i)) atTop (𝓝 A))
    (hb : Tendsto (fun i => capBody (hF i) (-(v i)) ⟨1-(q i).val, Ioo.one_sub_mem (q i).property⟩)
      atTop (𝓝 B)) : A = capBody hX u p := by
  have ht := (continuous_volume_real.tendsto X).comp hf
  have hp := tendsto_subtype_rng.mp hq
  apply cap_determined hX (subset_limit ha hf (fun _ _ hx => hx.1))
    (subset_limit hb hf (fun _ _ hx => hx.1))
  · exact tendsto_nhds_unique ((continuous_volume_real.tendsto A).comp ha)
      ((hp.mul ht).congr fun i => (volume_capBody (hF i) (v i) (q i)).symm)
  · exact tendsto_nhds_unique ((continuous_volume_real.tendsto B).comp hb)
      (((tendsto_const_nhds.sub hp).mul ht).congr fun i =>
        (volume_capBody (hF i) (-(v i)) ⟨1-(q i).val, Ioo.one_sub_mem (q i).property⟩).symm)
  · exact le_of_tendsto' ((support_limit ha hv.neg).add (support_limit hb hv))
      (fun i => cap_separated (hF i) (v i) (q i))

/-- Hausdorff convergence of bodies, convergence of normals and
convergence of the volume fractions imply convergence of the caps. -/
theorem tendsto_capBody_joint
    (hF : ∀ i, (interior (F i : Set (E n))).Nonempty)
    (hX : (interior (X : Set (E n))).Nonempty)
    (hf : Tendsto F atTop (𝓝 X)) (hv : Tendsto v atTop (𝓝 u)) (hq : Tendsto q atTop (𝓝 p)) :
    Tendsto (fun i => capBody (hF i) (v i) (q i)) atTop (𝓝 (capBody hX u p)) := by
  let A (i : ℕ) := capBody (hF i) (v i) (q i)
  let B (i : ℕ) := capBody (hF i) (-(v i)) ⟨1-(q i).val, Ioo.one_sub_mem (q i).property⟩
  have hu := NonemptyCompacts.isCompact_biUnion_coe_of_isCompact
    (hf.isCompact_insert_range.image ConvexBody.isometry_toNonemptyCompacts.continuous)
  obtain ⟨S,hs,hmem⟩ : ∃ S : Set (ConvexBody (E n)), IsCompact S ∧
      ∀ i, ∀ D : ConvexBody (E n), D ≤ F i → D ∈ S := by
    refine ⟨_, ConvexBody.isCompact_setOf_subset hu, ?_⟩
    intro i D hD x hx
    exact mem_biUnion (mem_image_of_mem _ (mem_insert_of_mem _ (mem_range_self i))) (hD hx)
  apply tendsto_of_subseq_tendsto
  intro φ hφ
  obtain ⟨⟨D, E'⟩, _, ψ, hψ, ht⟩ := (hs.prod hs).tendsto_subseq
    (x := fun i => (A (φ i), B (φ i))) (fun i =>
      ⟨hmem _ _ (fun _ hx => hx.1), hmem _ _ (fun _ hx => hx.1)⟩)
  have he : D = capBody hX u p := limit_cap_pair
    (fun i => hF (φ (ψ i))) hX ((hf.comp hφ).comp hψ.tendsto_atTop)
    ((hv.comp hφ).comp hψ.tendsto_atTop) ((hq.comp hφ).comp hψ.tendsto_atTop)
    ht.fst_nhds ht.snd_nhds
  exact ⟨ψ, he ▸ ht.fst_nhds⟩

/-- Convergence for the same cut, specified by normal and fraction. -/
theorem tendsto_capBody
    (hF : ∀ i, (interior (F i : Set (E n))).Nonempty)
    (hX : (interior (X : Set (E n))).Nonempty)
    (hf : Tendsto F atTop (𝓝 X)) (u : U n) (p : Ioo (0 : ℝ) 1) :
    Tendsto (fun i => capBody (hF i) u p) atTop (𝓝 (capBody hX u p)) :=
  tendsto_capBody_joint hF hX hf tendsto_const_nhds tendsto_const_nhds

theorem continuous_capBody_joint :
    Continuous (fun t :
      {A : ConvexBody (E n) // (interior (A : Set (E n))).Nonempty} ×
        U n × Ioo (0 : ℝ) 1 => capBody t.1.property t.2.1 t.2.2) := by
  refine continuous_iff_continuousAt.mpr fun t => tendsto_iff_seq_tendsto.mpr fun z hz => ?_
  exact tendsto_capBody_joint (fun i => (z i).1.property) t.1.property
    (tendsto_subtype_rng.mp hz.fst_nhds) hz.snd_nhds.fst_nhds hz.snd_nhds.snd_nhds

end Limits

end Dar.Boundary
