module

public import Dar.ChartDomain

@[expose] public section

/-!
# Local interpolation by finitely many section bodies

On directions represented at every vertex of a parameter simplex,
the section at an interior point has the same exposed faces as the
weighted sum of the vertex sections. Hence their area measures agree
on these directions after any fixed summand has been added.
-/

open Set ConvexBody Filter Topology MeasureTheory
open scoped Pointwise RealInnerProductSpace NNReal ENNReal
namespace Dar.Boundary.Chart
open Competitor

variable {n j : ℕ} {F : Frame n j} {K L Y : ConvexBody (E n)}
  {u : U n} {a s : ℝ} {z : ℝ × F.Vᗮ} {t q : F.Vᗮ} {ι : Type}

theorem blend_complement (K L : ConvexBody (E n)) (ha : a ∈ Ioo (0:ℝ) 1) :
    blend K L a + blend K L (1-a) = K+L := by
  apply eq_iff_forall_innerSupportFun_sphere_eq.mpr
  intro u
  have hb : 1-a ∈ Ioo (0:ℝ) 1 := ⟨sub_pos.mpr ha.2,sub_lt_self _ ha.1⟩
  rw [innerSupportFun_add,innerSupportFun_add]
  change h _ u + h _ u = h K u + h L u
  rw [blend_support _ _ ha,blend_support _ _ hb]
  ring

theorem blend_parallel (hs : 0 < s) (hk : K = Y+s • unitBall n)
    (ha : a ∈ Ioo (0:ℝ) 1) (L : ConvexBody (E n)) :
    blend K L a = blend Y L a + ((1-a)*s) • unitBall n := by
  apply eq_iff_forall_innerSupportFun_sphere_eq.mpr
  intro u
  rw [innerSupportFun_add,innerSupportFun_smul (mul_nonneg (sub_nonneg.mpr ha.2.le) hs.le)]
  change h _ u = h _ u + _
  rw [blend_support _ _ ha,blend_support _ _ ha,hk,h,h,innerSupportFun_add,innerSupportFun_smul hs.le]
  unfold h
  ring

theorem weighted_blend [Fintype ι] (K L : ConvexBody (E n))
    {b w : ι → ℝ} (hb : ∀ i, b i ∈ Ioo (0:ℝ) 1) (hw : ∀ i, 0 < w i)
    (hw' : ∑ i, w i = 1) (ha : a ∈ Ioo (0:ℝ) 1) (he : ∑ i, w i * b i = a) :
    ∑ i, w i • blend K L (b i) = blend K L a := by
  apply eq_iff_forall_innerSupportFun_sphere_eq.mpr
  intro u
  rw [innerSupportFun_finset_sum]
  change (∑ i, h _ u) = h _ u
  rw [blend_support _ _ ha]
  have h₁ (i) : h (w i • blend K L (b i)) u =
      w i * ((1-b i)*h K u + b i*h L u) := by
    rw [← blend_support _ _ (hb i),h,innerSupportFun_smul (hw i).le]
    rfl
  simp_rw [h₁,mul_add,←mul_assoc,Finset.sum_add_distrib,← Finset.sum_mul,he,
    mul_one_sub,Finset.sum_sub_distrib,hw',he]

namespace Frame

theorem inj_add_right (h : InjOn F.index (exposed (K+L) u)) :
    InjOn F.index (exposed K u) := by
  obtain ⟨z,hz⟩ := (show (exposed L u).Nonempty from L.exists_mem_inner_eq_innerSupportFun u.val)
  rw [exposed_add] at h
  intro x hx y hy he
  exact add_right_cancel (h (x₁ := x+z) (x₂ := y+z)
    ⟨x,hx,z,hz,rfl⟩ ⟨y,hy,z,hz,rfl⟩ (by rw [map_add,map_add,he]))

theorem inj_blend (h : InjOn F.index (exposed (K+L) u)) (ha : a ∈ Ioo (0:ℝ) 1) :
    InjOn F.index (exposed (blend K L a) u) :=
  inj_add_right (L := blend K L (1-a)) (by rw [blend_complement _ _ ha]; exact h)

theorem reaches_add (ht : u ∈ F.reaches K t) (hq : u ∈ F.reaches L q) :
    u ∈ F.reaches (K+L) (t+q) := by
  obtain ⟨x,hx⟩ := ht
  obtain ⟨y,hy⟩ := hq
  refine ⟨x+y,?_⟩
  change _ ∈ exposed _ _
  rw [point_plus,exposed_add]
  exact ⟨_,hx,_,hy,rfl⟩

theorem Active.many {C : ι → ConvexBody (E n)} {p : ι → F.Vᗮ}
    (hc : ∀ i, F.Active (C i) (p i)) (hr : ∀ i, u ∈ F.reaches (C i) (p i))
    (I : Finset ι) (hi : I.Nonempty) (hin : InjOn F.index (exposed (∑ i ∈ I, C i) u)) :
    F.Active (∑ i ∈ I, C i) (∑ i ∈ I, p i) ∧
    u ∈ F.reaches (∑ i ∈ I, C i) (∑ i ∈ I, p i) ∧
    (_root_.interior (↑(∑ i ∈ I, F.body (C i) (p i)) : Set (E j))).Nonempty ∧
    exposed (F.body (∑ i ∈ I, C i) (∑ i ∈ I, p i)) (F.direction u) =
      exposed (∑ i ∈ I, F.body (C i) (p i)) (F.direction u) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp at hi
  | @insert i I hn ih =>
    by_cases h0 : I.Nonempty
    · rw [Finset.sum_insert hn] at hin
      have h' : InjOn F.index (exposed (∑ i ∈ I, C i) u) :=
        inj_add_right (L := C i) (by rw [add_comm]; exact hin)
      obtain ⟨ht,hd,_,he⟩ := ih h0 h'
      simp only [Finset.sum_insert hn]
      refine ⟨(hc i).add ht,reaches_add (hr i) hd,Ellipsoid.full_add (hc i).body_full _,?_⟩
      rw [(hc i).sum_exposed ht (hr i) hd hin,exposed_add,he,← exposed_add]
    · rw [Finset.not_nonempty_iff_eq_empty.mp h0]
      simp
      exact ⟨hc i,hr i,(hc i).body_full⟩

noncomputable def sectionAt (F : Frame n j) (K L : ConvexBody (E n)) (z : ℝ × F.Vᗮ) :=
  F.body (blend K L z.1) z.2

theorem active_domain (hs : 0 < s) (hk : K = Y+s • unitBall n)
    (hu : 0 < ⟪u.val,F.axis.val⟫) (hz : z ∈ F.domain K L u) :
    F.Active (blend K L z.1) z.2 ∧ u ∈ F.reaches (blend K L z.1) z.2 := by
  obtain ⟨ha,hz⟩ := mem_domain.mp hz
  have hr := (F.foot_mem (blend K L z.1) u _).mp (interior_subset hz)
  obtain ⟨x,hx⟩ := hr
  exact ⟨active_of_bundle (mul_pos (sub_pos.mpr ha.2) hs) (blend_parallel hs hk ha L) hx
    (F.direction_pos hu).1, x,hx⟩

theorem section_many [Fintype ι] [Nonempty ι]
    (hs : 0 < s) (hk : K = Y+s • unitBall n)
    (hu : 0 < ⟪u.val,F.axis.val⟫) (hin : InjOn F.index (exposed (K+L) u))
    {c : ι → ℝ × F.Vᗮ} (hc : ∀ i, c i ∈ F.domain K L u) {w : ι → ℝ}
    (hw : ∀ i, 0 < w i) (hw' : ∑ i, w i = 1) (he : ∑ i, w i • c i = z) :
    (interior (↑(F.sectionAt K L z) : Set (E j))).Nonempty ∧
    (interior (↑(∑ i, w i • F.sectionAt K L (c i)) : Set (E j))).Nonempty ∧
    exposed (F.sectionAt K L z) (F.direction u) =
      exposed (∑ i, w i • F.sectionAt K L (c i)) (F.direction u) := by
  have h₁ : ∑ i, w i * (c i).1 = z.1 := by
    simpa only [Prod.fst_sum,Prod.smul_fst,smul_eq_mul] using congrArg Prod.fst he
  have h₂ : ∑ i, w i • (c i).2 = z.2 := by
    simpa only [Prod.snd_sum,Prod.smul_snd] using congrArg Prod.snd he
  have hz : z ∈ F.domain K L u := he ▸ (F.convex_domain K L u).sum_mem
    (fun i _ => (hw i).le) hw' (fun i _ => hc i)
  have ha := (mem_domain.mp hz).1
  have h₃ := weighted_blend K L (b := fun i => (c i).1)
    (fun i => (mem_domain.mp (hc i)).1) hw hw' ha h₁
  have hact := fun i => active_domain hs hk hu (hc i)
  have h₄ := Active.many (fun i => (hact i).1.smul (hw i))
    (fun i => reaches_smul (hact i).2 (hw i)) Finset.univ Finset.univ_nonempty
    (by rw [h₃]; exact inj_blend hin ha)
  rw [h₂,h₃] at h₄
  have h₅ (i) := (hact i).1.body_smul (hw i)
  simp_rw [h₅] at h₄
  exact ⟨h₄.1.body_full,h₄.2.2⟩

variable [NeZero j] {A : Set (U n)} {m : ℕ}

theorem area_cells (hj : 2 ≤ j) (hs : 0 < s) (hk : K = Y+s • unitBall n)
    (ha : MeasurableSet A) (he : ∀ u ∈ A, 0 < ⟪u.val,F.axis.val⟫)
    (hd : InjOn F.direction A) (hin : ∀ u ∈ A, InjOn F.index (exposed (K+L) u))
    (hz : z ∈ Cell.region (ℝ × F.Vᗮ) m) (hc : ∀ u ∈ A, ∀ i, Cell.point (ℝ × F.Vᗮ) m i ∈ F.domain K L u)
    (Z : ConvexBody (E j)) :
    areaMeasure (j-1) (F.sectionAt K L z + Z) (F.direction '' A) =
    areaMeasure (j-1) ((∑ i, Cell.weight (ℝ × F.Vᗮ) m i z •
      F.sectionAt K L (Cell.point (ℝ × F.Vᗮ) m i)) + Z) (F.direction '' A) := by
  obtain h₀ | ⟨u,hu⟩ := A.eq_empty_or_nonempty
  · simp [h₀]
  have h (v) (hv : v ∈ A) := section_many hs hk (he v hv) (hin v hv) (hc v hv)
    (w := fun i => Cell.weight _ m i z) hz (Cell.sum m z) (Cell.combine m z)
  have hm := ha.image_of_continuousOn_injOn
    (F.continuousOn_direction.mono fun v hv => (F.direction_pos (he v hv)).1) hd
  have hg := area_exposed_add hj (h u hu).1 (h u hu).2.1 hm
    (by rintro _ ⟨v,hv,rfl⟩; exact (h v hv).2.2) Z
  simpa only [Measure.restrict_apply_univ] using congrArg (fun μ => μ univ) hg

end Frame
end Dar.Boundary.Chart
