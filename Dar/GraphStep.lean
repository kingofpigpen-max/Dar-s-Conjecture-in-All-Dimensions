module

public import Dar.GraphSlices

@[expose] public section

/-!
# The midpoint step for actual sections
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

set_option maxHeartbeats 600000 in
theorem Data.step (h : Site F K L A δ) (hs : 0 < s) (hk : K = Y+s • unitBall n)
    (hB : F.Trace K L u B) (ho : o ∈ F.domain K L u)
    {τ : ℝ} (ht : τ ∈ Ioo (0:ℝ) 1)
    (hz : z = midpoint ℝ x y) (hm : z = midpoint ℝ a b)
    (hx : x = (1-τ) • z + τ • a) (hy : y = (1-τ) • z + τ • b)
    (H : Data F K L A u z x y a b) :
    let P := F.centered K L u
    let E := plane F.vertical (LinearMap.range (B o).toLinearMap)
    ∃ D : Set (U n), (P z).Dense D ∧ Contact.Aligned D E (P z) (P x) (P y) ∧
      Compare D (P z).point (P x).point ∧ Compare D (P z).point (P y).point ∧
      Contact.Between D (P z) (P a) (P b) ∧ Contact.Interpolates D (P z) (P a) (P x) τ ∧
      Contact.Interpolates D (P z) (P b) (P y) τ := by
  obtain ⟨D,hd,hu,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀⟩ := H
  refine ⟨D,h₁,?_,h₂,h₃,?_,?_,?_⟩
  · rw [hz] at h₅ ⊢
    apply Frame.aligned h hs hk hd hu h₆ h₇ h₅ h₄
    intro v hv
    rw [h₁₀ v hv,hB.rank ho (h₆ u hu)]
  · rw [hm]
    exact Frame.between h hs hk hd hu h₈ h₉
  · rw [hx]
    exact Frame.interpolates h hd hu (fun v hv => (h₅ v hv).1) h₈ ht
  · rw [hy]
    exact Frame.interpolates h hd hu (fun v hv => (h₅ v hv).1) h₉ ht

variable {p : (ℝ × F.Vᗮ) × (ℝ × F.Vᗮ)}

omit [NeZero j] in
theorem extended_mem {ρ : ℚ} (hρ : 0 < ρ)
    (hs : ∀ t ∈ Icc (-2*(ρ:ℝ)) (1+2*(ρ:ℝ)), along p t ∈ F.domain K L u)
    (w : ℚ) (hw : w ∈ Contact.extended ρ) : along p w ∈ F.domain K L u := by
  apply hs
  have hr : (0:ℝ) < ρ := by exact_mod_cast hρ
  have ht : -(ρ:ℝ) ≤ w ∧ (w:ℝ) ≤ 1+ρ := by
    unfold Contact.extended at hw
    exact_mod_cast hw
  constructor <;> linarith

theorem along_fits {ρ : ℚ} (hρ : 0 < ρ)
    (hi : InjOn F.index (exposed (K+L) u)) (hp : 0 < ⟪u.val,F.axis.val⟫)
    (hs : ∀ t ∈ Icc (-2*(ρ:ℝ)) (1+2*(ρ:ℝ)), along p t ∈ F.domain K L u) :
    ∃ c ∈ Ioo (0:ℝ) 1, ∀ i ∈ Contact.extended ρ, ∀ j ∈ Contact.extended ρ,
      Contact.Into c (F.centered K L u (along p i)) (F.centered K L u (along p j)) := by
  obtain ⟨c,hc,he⟩ := along_coefficient hρ hs
  refine ⟨c,hc,?_⟩
  intro i hi' j hj
  obtain ⟨z,hz,he'⟩ := he i hi' j hj
  rw [he']
  exact Frame.fits hi hp (extended_mem hρ hs i hi') hz hc.1 (sub_pos.mpr hc.2) (add_sub_cancel _ _)

end Site
end Dar.Boundary.Chart
