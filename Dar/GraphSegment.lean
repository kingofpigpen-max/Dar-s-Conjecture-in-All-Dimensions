module

public import Dar.GraphStep
public import Dar.GraphExtension

@[expose] public section

/-!
# The inverse midpoint identity

We first prove the identity on almost every selected line. The dense
family of pairs is fixed before choosing the normal. Continuity on the
open parameter domain gives the identity for every pair there.
-/

open Set ConvexBody Filter Topology MeasureTheory Module
open scoped RealInnerProductSpace Pointwise

namespace Dar.Boundary.Chart
open Competitor Sections

variable {n j : ℕ} [NeZero j] {F : Frame n j} {K L Y : ConvexBody (E n)}
  {s : ℝ} {u v : U n} {x y z o : ℝ × F.Vᗮ}
  {B : ℝ × F.Vᗮ → E j →L[ℝ] E j}

variable {D A : Set (U n)} {δ : ℝ} {η : Measure (U n)}
  {f : U n × (ℝ × F.Vᗮ) → ℝ} {a b : ℝ × F.Vᗮ}

namespace Site

set_option maxHeartbeats 1200000 in
theorem segment (h : Site F K L A δ) (hj : 2 ≤ j) (hs : 0 < s)
    (hk : K = Y+s • unitBall n) (hf : Law F K L A η 0 f) (ht : Traces F K L A η f) :
    SegmentLaw F K L A η f := by
  intro p hP
  let g := fun t : ℚ => along p t
  let Q := Contact.extended
  have hR := ae_all_iff.mpr fun t => h.regular_at hj hs hk hf (hP t)
  have hD := ae_all_iff.mpr fun t : ℚ => ae_all_iff.mpr fun d : ℚ =>
    ae_all_iff.mpr fun ρ : ℚ => h.data hj hs hk hf ht (hP t)
      (hP (t-d)) (hP (t+d)) (g (t-ρ)) (g (t+ρ))
  filter_upwards [hR,hD] with u hr hd hA hp B hB o ho hx hy
  obtain ⟨ρ,hρ,hO⟩ := along_extend (F.open_domain K L u) (F.convex_domain K L u) hx hy
  obtain ⟨c,hc,hf'⟩ := along_fits hρ hB.inj hB.pos hO
  let P := fun w => F.centered K L u (g w)
  let W := LinearMap.range (B o).toLinearMap
  let H := plane F.vertical W
  have he (t : ℚ) (ht : t ∈ Q ρ) : g t ∈ F.domain K L u := extended_mem hρ hO t ht
  have h₁ (t : ℚ) (ht : t ∈ Q ρ) :=
    hr t hA (he t ht) (hp _ (he t ht))
  have h₂ (t : ℚ) (ht : t ∈ Q ρ) : Contact.Regular (P t) H :=
    hB.regular ho (h₁ t ht).1 (h₁ t ht).2
  have h₃ (t : ℚ) (ht : 0 ≤ t) (ht' : t ≤ 1) : t ∈ Q ρ :=
    ⟨by linarith,by linarith⟩
  have hm : ((P (1/2)).block H).inverse =
      midpoint ℝ ((P 0).block H).inverse ((P 1).block H).inverse := by
    apply Contact.segment_inverse (P:=P) hρ hc.1 hc.2.le hf' h₂
      (hB.positive_on ho (h₁ 0 (h₃ 0 le_rfl zero_le_one)).1)
    intro t ht d hd'
    obtain ⟨ht₁,ht₂⟩ := ht
    obtain ⟨hd₁,hd₂⟩ := hd'
    have H₁ := he t (h₃ t ht₁ ht₂)
    have H₂ := he (t-d) ⟨by linarith,by linarith⟩
    have H₃ := he (t+d) ⟨by linarith,by linarith⟩
    have H₄ := he (t-ρ) ⟨by linarith,by linarith⟩
    have H₅ := he (t+ρ) ⟨by linarith,by linarith⟩
    have ht' : (d:ℝ)/ρ ∈ Ioo (0:ℝ) 1 :=
      ⟨by positivity,(div_lt_one (by positivity)).mpr (by exact_mod_cast hd₂)⟩
    have hb := along_step p t d ρ hρ
    exact (hd t d ρ hA hp H₁ H₂ H₃ H₄ H₅).step h hs hk hB ho ht'
      (along_mid p t d) (along_mid p t ρ) hb.1 hb.2
  have hmid : g (1/2) = midpoint ℝ p.1 p.2 := by
    have h' := along_mid p (1/2) (1/2)
    norm_num [g] at h' ⊢
    exact h'
  have hh := hB.inverse ho (h₁ (1/2) (h₃ _ (by norm_num) (by norm_num))).1
    (h₁ 0 (h₃ _ le_rfl zero_le_one)).1 (h₁ 1 (h₃ _ zero_le_one le_rfl)).1 hm
  change Transverse.radius W B (g (1/2)) =
    midpoint ℝ (Transverse.radius W B (g 0)) (Transverse.radius W B (g 1)) at hh
  rw [hmid] at hh
  simpa [g,W] using hh

end Site

theorem midpoint_input (n : ℕ) [NeZero n] : MidpointInput n := by
  intro j _ hn hj F K L Y Z s t δ A h hfull hs hk ht hl η _ hη f hf
  exact h.midpointLaw hn hj hs hk hfull hf
    (h.segment hj hs hk hf (h.traces hn hj hs hk hη hfull hf))

end Dar.Boundary.Chart
