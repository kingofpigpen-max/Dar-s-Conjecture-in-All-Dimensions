module

public import Dar.ChartCells

@[expose] public section

/-!
# The open set of admissible parameters

We work on a segment of bodies containing both normalized summands
in its interior. A parameter consists of the coordinate on this
segment and the transverse coordinate of the cutting plane.
-/

open Set ConvexBody Filter Topology MeasureTheory
open scoped Pointwise RealInnerProductSpace NNReal ENNReal
namespace Dar.Boundary.Chart

section
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {P Q : Set Y}
  {z : ℝ × Y}

def slab (P Q : Set Y) : Set (ℝ × Y) :=
  {z | z.1 ∈ Ioo (0:ℝ) 1 ∧ z.2 ∈ (1-z.1) • P + z.1 • Q}

theorem convex_slab (hp : Convex ℝ P) (hq : Convex ℝ Q) : Convex ℝ (slab P Q) := by
  rintro x ⟨hx,p,hp',q,hq',he⟩ y ⟨hy,r,hr,s,hs,he'⟩ a b ha hb hab
  refine ⟨convex_Ioo _ _ hx hy ha hb hab,?_⟩
  change p+q = x.2 at he
  change r+s = y.2 at he'
  change a • x.2 + b • y.2 ∈ (1-(a*x.1+b*y.1)) • P + (a*x.1+b*y.1) • Q
  rw [←he,←he',show 1-(a*x.1+b*y.1) = a*(1-x.1)+b*(1-y.1) by nlinarith,
    hp.add_smul (mul_nonneg ha (sub_nonneg.mpr hx.2.le)) (mul_nonneg hb (sub_nonneg.mpr hy.2.le)),
    hq.add_smul (mul_nonneg ha hx.1.le) (mul_nonneg hb hy.1.le),
    mul_smul,mul_smul,mul_smul,mul_smul]
  exact ⟨_,⟨_,⟨p,hp',rfl⟩,_,⟨r,hr,rfl⟩,rfl⟩,_,⟨_,⟨q,hq',rfl⟩,_,⟨s,hs,rfl⟩,rfl⟩,
    by simp only [smul_add]; abel⟩

theorem compact_slab (hp : IsCompact P) (hq : IsCompact Q) :
    IsCompact (closure (interior (slab P Q))) := by
  let f := fun x : ℝ × Y × Y => (x.1, (1-x.1) • x.2.1 + x.1 • x.2.2)
  have hc := (isCompact_Icc (a := (0:ℝ)) (b := 1)).prod (hp.prod hq)
  apply (hc.image (show Continuous f by unfold f; fun_prop)).of_isClosed_subset isClosed_closure
  apply closure_minimal _ (hc.image (show Continuous f by unfold f; fun_prop)).isClosed
  apply interior_subset.trans
  rintro ⟨a,t⟩ ⟨ha,_,⟨p,hp,rfl⟩,_,⟨q,hq,rfl⟩,he⟩
  exact ⟨(a,p,q),⟨Ioo_subset_Icc_self ha,hp,hq⟩,Prod.ext rfl he⟩

theorem interior_slab_iff (hp : Convex ℝ P) (hq : Convex ℝ Q)
    (hp' : P.Nonempty) (hq' : Q.Nonempty) :
    z ∈ interior (slab P Q) ↔
      z.1 ∈ Ioo (0:ℝ) 1 ∧ z.2 ∈ interior ((1-z.1) • P + z.1 • Q) := by
  constructor
  · intro hz
    have hz' := interior_subset hz
    refine ⟨hz'.1,mem_interior_iff_mem_nhds.mpr ?_⟩
    have h : Continuous (Prod.mk z.1 : Y → ℝ × Y) := continuous_const.prodMk continuous_id
    filter_upwards [h.continuousAt.preimage_mem_nhds (x := z.2)
      (mem_interior_iff_mem_nhds.mp hz)] with y hy
    exact hy.2
  rintro ⟨ha,ht⟩
  obtain ⟨p,hp₀⟩ := hp'
  obtain ⟨q,hq₀⟩ := hq'
  let f := fun a : ℝ => (1-a) • p + a • q
  have hf : Continuous f := by unfold f; fun_prop
  have h₁ : ContinuousAt (fun ε : ℝ => (1-ε)⁻¹ • (z.2 - ε • f z.1)) 0 := by
    fun_prop (disch := norm_num)
  have h₂ := h₁.continuousWithinAt (s := Ioi (0:ℝ))
  have h₃ : ∀ᶠ ε : ℝ in 𝓝[>] 0, (1-ε)⁻¹ • (z.2 - ε • f z.1) ∈
      interior ((1-z.1) • P + z.1 • Q) := h₂.eventually (isOpen_interior.eventually_mem (by simpa))
  have h₀ : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioo (0:ℝ) 1 :=
    Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨ε,⟨hε,hε'⟩,h₄⟩ := (h₀.and h₃).exists
  let g := fun w : ℝ × Y => (w.1 - (1-ε)*z.1) / ε
  have hg : Continuous g := by unfold g; fun_prop
  have hgz : g z = z.1 := by unfold g; field_simp; ring
  let k := fun w : ℝ × Y => (1-ε)⁻¹ • (w.2 - ε • f (g w))
  have hk : Continuous k := by unfold k; fun_prop
  have hga : ∀ᶠ w in 𝓝 z, g w ∈ Ioo (0:ℝ) 1 :=
    hg.continuousAt.eventually (isOpen_Ioo.eventually_mem (by rw [hgz]; exact ha))
  have hkb : ∀ᶠ w in 𝓝 z, k w ∈ interior ((1-z.1) • P + z.1 • Q) :=
    hk.continuousAt.eventually (isOpen_interior.eventually_mem (by unfold k; rw [hgz]; exact h₄))
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [hga,hkb] with w hgw hkw
  have he : (1-ε) • (z.1,k w) + ε • (g w,f (g w)) = w := by
    apply Prod.ext
    · change (1-ε)*z.1 + ε*g w = w.1
      unfold g
      field_simp
      ring
    · change (1-ε) • k w + ε • f (g w) = w.2
      unfold k
      rw [smul_inv_smul₀ (sub_pos.mpr hε').ne',sub_add_cancel]
  rw [← he]
  exact convex_slab hp hq (x := (z.1,k w)) ⟨ha,interior_subset hkw⟩
    (y := (g w,f (g w))) ⟨hgw,_,⟨p,hp₀,rfl⟩,_,⟨q,hq₀,rfl⟩,rfl⟩
    (sub_nonneg.mpr hε'.le) hε.le (sub_add_cancel _ _)

end


open Competitor
variable {n j : ℕ} {F : Frame n j} {K L : ConvexBody (E n)}
  {u : U n} {a : ℝ} {z : ℝ × F.Vᗮ}

noncomputable def blend (K L : ConvexBody (E n)) (a : ℝ) :=
  (1-a) • K + a • L

theorem blend_support (K L : ConvexBody (E n)) (ha : a ∈ Ioo (0:ℝ) 1) (u : U n) :
    h (blend K L a) u = (1-a)*h K u + a*h L u := by
  rw [blend,h,innerSupportFun_add,innerSupportFun_smul (sub_nonneg.mpr ha.2.le),
    innerSupportFun_smul ha.1.le]
  rfl

namespace Frame

theorem nonempty_foot (F : Frame n j) (K : ConvexBody (E n)) (u : U n) :
    (F.foot K u).Nonempty :=
  (show (exposed K u).Nonempty from K.exists_mem_inner_eq_innerSupportFun u.val).image F.index

theorem foot_smul (F : Frame n j) (K : ConvexBody (E n)) (ha : 0 < a) (u : U n) :
    F.foot (a • K) u = a • F.foot K u := by
  rw [foot,exposed_smul K u ha,foot]
  ext x
  constructor
  · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨_,⟨y,hy,rfl⟩,(map_smul F.index a y).symm⟩
  · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨_,⟨y,hy,rfl⟩,map_smul F.index a y⟩

theorem foot_blend (F : Frame n j) (K L : ConvexBody (E n)) (ha : a ∈ Ioo (0:ℝ) 1) (u : U n) :
    F.foot (blend K L a) u = (1-a) • F.foot K u + a • F.foot L u := by
  rw [blend,← F.foot_smul K (sub_pos.mpr ha.2),← F.foot_smul L ha.1,foot,exposed_add,Set.image_add]
  rfl

noncomputable def domain (F : Frame n j) (K L : ConvexBody (E n)) (u : U n) :=
  interior (slab (F.foot K u) (F.foot L u))

theorem open_domain (F : Frame n j) (K L : ConvexBody (E n)) (u : U n) :
    IsOpen (F.domain K L u) := isOpen_interior

theorem convex_domain (F : Frame n j) (K L : ConvexBody (E n)) (u : U n) :
    Convex ℝ (F.domain K L u) :=
  (convex_slab (F.convex_foot K u) (F.convex_foot L u)).interior

theorem compact_domain (F : Frame n j) (K L : ConvexBody (E n)) (u : U n) :
    IsCompact (closure (F.domain K L u)) :=
  compact_slab (F.compact_foot K u) (F.compact_foot L u)

theorem mem_domain : z ∈ F.domain K L u ↔
    z.1 ∈ Ioo (0:ℝ) 1 ∧ z.2 ∈ interior (F.foot (blend K L z.1) u) := by
  rw [domain,interior_slab_iff (F.convex_foot K u) (F.convex_foot L u)
    (F.nonempty_foot K u) (F.nonempty_foot L u)]
  exact and_congr_right fun ha => by rw [foot_blend F K L ha]

theorem measurable_domain (F : Frame n j) (K L : ConvexBody (E n)) (z : ℝ × F.Vᗮ) :
    MeasurableSet {u | z ∈ F.domain K L u} := by
  simp_rw [mem_domain]
  by_cases h : z.1 ∈ Ioo (0:ℝ) 1
  · simp only [h,true_and]
    exact (F.measurable_interior (blend K L z.1)).preimage
      (measurable_id.prodMk (measurable_const (a := z.2)))
  simp [h]

noncomputable def cells (F : Frame n j) (K L : ConvexBody (E n)) (m : ℕ) : Set (U n) :=
  {u | ∀ i, Cell.point (ℝ × F.Vᗮ) m i ∈ F.domain K L u}

theorem measurable_cells (F : Frame n j) (K L : ConvexBody (E n)) (m : ℕ) :
    MeasurableSet (F.cells K L m) := by
  simp only [cells,ofPred_forall]
  exact MeasurableSet.iInter fun _ => F.measurable_domain K L _

theorem cells_cover (F : Frame n j) (K L : ConvexBody (E n)) (u : U n) (z : ℝ × F.Vᗮ) :
    z ∈ F.domain K L u ↔ ∃ m, u ∈ F.cells K L m ∧ z ∈ Cell.region (ℝ × F.Vᗮ) m := by
  constructor
  · intro hz
    obtain ⟨m,hz,hm⟩ := Cell.cover (F.open_domain K L u) hz
    exact ⟨m,hm,hz⟩
  · rintro ⟨m,hm,hz⟩
    have h := (F.convex_domain K L u).sum_mem
      (w := fun i => Cell.weight (ℝ × F.Vᗮ) m i z) (fun i _ => (hz i).le)
      (Cell.sum m z) (z := Cell.point (ℝ × F.Vᗮ) m) (fun i _ => hm i)
    rwa [Cell.combine] at h

end Frame
end Dar.Boundary.Chart
