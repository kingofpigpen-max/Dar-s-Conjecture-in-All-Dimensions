module

public import Dar.GraphSelection
public import Dar.SectionLines
public import Dar.MidpointInput

@[expose] public section

/-!
# Extension of the inverse midpoint identity

A countable dense family of pairs suffices for the identity at almost every
normal. On the common positive range the inverse is continuous, so both
endpoints may be moved simultaneously after fixing the normal.
-/

open Set ConvexBody Filter Topology MeasureTheory
open scoped Pointwise RealInnerProductSpace

namespace Dar.Boundary.Chart.Site
open Competitor

variable {n j : ℕ} {F : Frame n j} {K L Y : ConvexBody (E n)}
  {s δ : ℝ} {A : Set (U n)} {η : Measure (U n)}
  {f : U n × (ℝ × F.Vᗮ) → ℝ}

def SegmentLaw (F : Frame n j) (K L : ConvexBody (E n)) (A : Set (U n))
    (η : Measure (U n)) (f : U n × (ℝ × F.Vᗮ) → ℝ) : Prop :=
  ∀ p : (ℝ × F.Vᗮ) × (ℝ × F.Vᗮ), (∀ t : ℚ, AtParameter F K L A η f (along p t)) →
    ∀ᵐ u ∂η, u ∈ A → (∀ z ∈ F.domain K L u, 0 < f (u,z)) →
      ∀ B, F.Trace K L u B → ∀ o ∈ F.domain K L u,
        p.1 ∈ F.domain K L u → p.2 ∈ F.domain K L u →
        Transverse.radius (LinearMap.range (B o).toLinearMap) B (midpoint ℝ p.1 p.2) =
          midpoint ℝ (Transverse.radius (LinearMap.range (B o).toLinearMap) B p.1)
            (Transverse.radius (LinearMap.range (B o).toLinearMap) B p.2)

private theorem extend_pairs {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {O : Set V} (ho : IsOpen O) (hc : Convex ℝ O)
    {p : ℕ → V × V} (hd : DenseRange p) {R : V → W} (hr : ContinuousOn R O)
    (hm : ∀ i, (p i).1 ∈ O → (p i).2 ∈ O →
      R (midpoint ℝ (p i).1 (p i).2) = midpoint ℝ (R (p i).1) (R (p i).2)) :
    ∀ x ∈ O, ∀ y ∈ O, R (midpoint ℝ x y) = midpoint ℝ (R x) (R y) := by
  intro x hx y hy
  obtain ⟨z,hz,ht⟩ := mem_closure_iff_seq_limit.mp (hd (x,y))
  rw [nhds_prod_eq] at ht
  have h₁ : Tendsto (fun i => (z i).1) atTop (𝓝 x) := ht.fst
  have h₂ : Tendsto (fun i => (z i).2) atTop (𝓝 y) := ht.snd
  have h₃ : Tendsto (fun i => midpoint ℝ (z i).1 (z i).2) atTop (𝓝 (midpoint ℝ x y)) := by
    simp only [midpoint_eq_smul_add]
    exact (h₁.add h₂).const_smul _
  have h₄ : Tendsto (fun i => midpoint ℝ (R (z i).1) (R (z i).2)) atTop
      (𝓝 (midpoint ℝ (R x) (R y))) := by
    simp only [midpoint_eq_smul_add]
    exact (((hr.continuousAt (ho.mem_nhds hx)).tendsto.comp h₁).add
      ((hr.continuousAt (ho.mem_nhds hy)).tendsto.comp h₂)).const_smul _
  refine tendsto_nhds_unique ((hr.continuousAt (ho.mem_nhds (hc.midpoint_mem hx hy))).tendsto.comp h₃)
    (h₄.congr' ?_)
  filter_upwards [h₁.eventually (ho.eventually_mem hx),h₂.eventually (ho.eventually_mem hy)]
    with i hi hi'
  obtain ⟨k,hk⟩ := hz i
  simp only [Function.comp_apply,←hk] at hi hi' ⊢
  exact (hm k hi hi').symm

variable [NeZero n] [NeZero j] [IsFiniteMeasure η]

theorem traces (h : Site F K L A δ) (hn : 2 ≤ n) (hj : 2 ≤ j)
    (hs : 0 < s) (hk : K = Y+s • unitBall n) (hη : (joint (K+L)).map Prod.fst ≪ η)
    (hfull : ∀ u ∈ A, (interior (F.foot (K+L) u)).Nonempty)
    (hf : Law F K L A η 0 f) : Traces F K L A η f := by
  filter_upwards [h.extend hn hj hs hk hη hfull hf] with u hu hA hp
  obtain ⟨B,hB,he,_⟩ := hu hA hp
  exact ⟨B,h.transverse _ hA,h.positive _ hA,hB,he⟩

theorem midpointLaw (h : Site F K L A δ) (hn : 2 ≤ n) (hj : 2 ≤ j)
    (hs : 0 < s) (hk : K = Y+s • unitBall n)
    (hfull : ∀ u ∈ A, (interior (F.foot (K+L) u)).Nonempty)
    (hf : Law F K L A η 0 f) (seg : SegmentLaw F K L A η f) : MidpointLaw F K L A η f := by
  obtain ⟨p,hd,hp⟩ := h.lines hn hj hs hk hfull hf
  have hm := ae_all_iff.mpr fun i => seg (p i) (hp i)
  filter_upwards [hm] with u hu hA hpos B hB he o ho
  apply extend_pairs (F.open_domain K L u) (F.convex_domain K L u) hd (hB.radius_continuous ho)
  exact fun i => hu i hA hpos B ⟨h.transverse _ hA,h.positive _ hA,hB,he⟩ o ho

end Dar.Boundary.Chart.Site
