module

public import Dar.SectionEndpoints

@[expose] public section

/-!
# One normalization on a segment of parameters

Only one reference profile needs to be rounded. Two-sided comparison
with this profile supplies the same inner and outer radii at every
center, so the interpolation step does not depend on the center.
-/

open Set Filter Topology MeasureTheory Metric
open scoped RealInnerProductSpace Pointwise NNReal ENNReal

namespace Dar.Sections

variable {X ι : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] {D D' : Set X} {f g : X → ℝ} {G G' : X → X}
  {E : Submodule ℝ X} {l : Filter ι} {h : ι → ℝ} {L : ι → X ≃L[ℝ] X}
  {α C c : ℝ}

namespace Contact

variable {Y : Type*} {p q r : Contact X Y} {B : Set Y}

variable [MeasurableSpace X] [BorelSpace X]

theorem uniform_midpoint {u : Ultrafilter ℝ} (hu : (u : Filter ℝ) ≤ 𝓝[>] 0)
    (hl : CauchyLaw X u) {T : Set (Contact X Y)}
    (hc : 0 < c) (hc' : c ≤ 1) (hf : ∀ p ∈ T, ∀ q ∈ T, Into c p q)
    (hr : ∀ p ∈ T, Regular p E) (ho : p ∈ T)
    (hp : ∀ v ∈ E, v ≠ (0:X) → 0 < ⟪fderiv ℝ p.gradient 0 v,v⟫) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ τ ∈ Ioo 0 δ, ∀ {a b m q r : Contact X Y}, a ∈ T → b ∈ T →
      m ∈ T → q ∈ T → r ∈ T → ∀ B : Set Y, Dense m B → Aligned B E m q r →
      Compare B m.point q.point → Compare B m.point r.point → Between B m a b →
      Interpolates B m a q τ → Interpolates B m b r τ →
      (m.block E).inverse = midpoint ℝ (q.block E).inverse (r.block E).inverse := by
  obtain ⟨α,C,hα,hC,L,hL⟩ := (hr p ho).profile.round E hp
  have sp : Scale (u : Filter ℝ) E p.domain p.height p.gradient id L α C :=
    ⟨(hr p ho).profile,tendsto_id.mono_left hu,hα,hC,hL.filter_mono hu⟩
  have hs (q : Contact X Y) (hq : q ∈ T) :=
    sp.transfer (hr q hq).profile hc hc' (hf p ho q hq) (hf q hq p ho)
  let t := α*c/16
  let M := 12*(C/c)/c
  have hM : 0 < M := by unfold M; positivity
  have ht : 0 < t := by unfold t; positivity
  have ht' : t < α*c/8 := by unfold t; linarith [mul_pos hα hc]
  refine ⟨min 1 (t/2/M),by positivity,?_⟩
  intro τ hτ a b m q r ha hb hm hq hr' B hd hA hv hw he h₁ h₂
  have hτ' := lt_min_iff.mp hτ.2
  have hδ := (lt_div_iff₀ hM).mp hτ'.2
  apply midpoint_inverse hl (hr m hm) (hr q hq) (hr r hr') hd hA hv hw
    (hs m hm) (hs q hq) (hs r hr') ht ht'
  filter_upwards [(hs m hm).round,(hs m hm).pos] with i hi hi'
  exact ⟨he.enters (hr m hm).profile (hr a ha).profile (hr b hb).profile
      (hf a ha m hm) (hf b hb m hm) hc hc' h₁ ht ht' hτ.1.le hτ'.1.le hδ hi' hi,
    he.symm.enters (hr m hm).profile (hr b hb).profile (hr a ha).profile
      (hf b hb m hm) (hf a ha m hm) hc hc' h₂ ht ht' hτ.1.le hτ'.1.le hδ hi' hi⟩

end Contact
end Dar.Sections
