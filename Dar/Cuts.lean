module

public import Dar.SectionContinuity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

/-!
# Rigidity of a balanced cut and exclusion by parallel slabs

The equality proof uses the strict tangent inequality for the logarithm.
For the line case it suffices to rule out an open interval of mixed cuts.
At one interior height, choose a translation of the facet with larger
overlap. Keep that translation fixed throughout a small slab.
-/

open MeasureTheory Set Filter Topology

namespace Dar

private theorem cut_tangent {δ m d : ℝ} (hδ : 0 < δ) (hm : 0 < m) (hd : 0 < d)
    (h : 1 ≤ d * m ^ δ) :
    0 ≤ d - 1 + δ * (m - 1) ∧ (d - 1 + δ * (m - 1) = 0 → m = 1 ∧ d = 1) := by
  have hl := Real.log_le_log zero_lt_one h
  rw [Real.log_one, Real.log_mul hd.ne' (Real.rpow_pos_of_pos hm δ).ne',
    Real.log_rpow hm] at hl
  have hm' := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hm) hδ.le
  have hd' := Real.log_le_sub_one_of_pos hd
  refine ⟨by linarith, fun he => ⟨?_, ?_⟩⟩
  · by_contra hne
    linarith [mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos hm hne) hδ]
  · by_contra hne
    linarith [Real.log_lt_sub_one_of_pos hd hne]

/-- Lemma 3.4, the equality step. Here d₁ and d₂ denote the ratios
of the two normalized sum radii to the original sum radius. -/
theorem balanced_cut_rigidity {δ p q m₁ m₂ d₁ d₂ : ℝ}
    (hδ : 0 < δ) (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hm : p * m₁ + q * m₂ ≤ 1) (hd : p * d₁ + q * d₂ ≤ 1)
    (h₁ : 1 ≤ d₁ * m₁ ^ δ) (h₂ : 1 ≤ d₂ * m₂ ^ δ) :
    (m₁ = 1 ∧ d₁ = 1) ∧ (m₂ = 1 ∧ d₂ = 1) := by
  obtain ⟨l₁, e₁⟩ := cut_tangent hδ hm₁ hd₁ h₁
  obtain ⟨l₂, e₂⟩ := cut_tangent hδ hm₂ hd₂ h₂
  have htotal : p * (d₁ - 1 + δ * (m₁ - 1)) + q * (d₂ - 1 + δ * (m₂ - 1)) ≤ 0 := by
    linarith only [hd, hpq, mul_le_mul_of_nonneg_left hm hδ.le, congrArg (δ * ·) hpq]
  constructor
  · apply e₁
    exact le_antisymm (le_of_not_gt fun h => not_lt_of_ge htotal
      (add_pos_of_pos_of_nonneg (mul_pos hp h) (mul_nonneg hq.le l₂))) l₁
  · apply e₂
    exact le_antisymm (le_of_not_gt fun h => not_lt_of_ge htotal
      (add_pos_of_nonneg_of_pos (mul_nonneg hp.le l₁) (mul_pos hq h))) l₂

/-- A strict gain at one height persists through a slab. The translation
is fixed before the endpoints are chosen. -/
theorem slab_gain {f g : ℝ → ℝ} {l t r b : ℝ}
    (ht : t ∈ Ioo l r) (hf : ContinuousOn f (Ioo l r)) (hg : ContinuousOn g (Ioo l r))
    (hb : b < f t) (h : f t < g t) :
    ∃ a c, a < t ∧ t < c ∧ Icc a c ⊆ Ioo l r ∧
      (∀ x ∈ Icc a c, b < f x) ∧ (∫ x in a..c, f x) < ∫ x in a..c, g x := by
  have hi := Ioo_mem_nhds ht.1 ht.2
  have hft := (hf t ht).continuousAt hi
  have hgt := (hg t ht).continuousAt hi
  have hgood : {x | x ∈ Ioo l r ∧ b < f x ∧ f x < g x} ∈ 𝓝 t :=
    inter_mem hi (inter_mem (continuousAt_const.eventually_lt hft hb) (hft.eventually_lt hgt h))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hgood
  let a := t - ε / 2
  let c := t + ε / 2
  have ha : a < t := by unfold a; linarith
  have hc : t < c := by unfold c; linarith
  have hs : ∀ x ∈ Icc a c, x ∈ Ioo l r ∧ b < f x ∧ f x < g x := by
    intro x hx
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    change t - ε / 2 ≤ x ∧ x ≤ t + ε / 2 at hx
    constructor <;> linarith
  have hsub : Icc a c ⊆ Ioo l r := fun x hx => (hs x hx).1
  refine ⟨a, c, ha, hc, hsub, fun x hx => (hs x hx).2.1, ?_⟩
  exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (ha.trans hc) (hf.mono hsub) (hg.mono hsub)
    (fun x hx => (hs x ⟨hx.1.le, hx.2⟩).2.2.le) ⟨t, ⟨ha.le, hc.le⟩, h⟩

namespace Geometry

variable {j : ℕ} (G : Geometry)

/-- A section at a mixed cut is identified, up to the common volume
factor k of the normalization, with a facet of a minimizing pair. -/
def MixedFacet (w : ℝ) (H : ℝ) (f : Space j → ℝ) : Prop :=
  ∃ (P : Bodies (j+1)) (Q : Bodies j) (k : ℝ),
    (G.data w).Minimizer w (j+1) P ∧ 0 < k ∧ G.sectionPair j P Q (k * H) ∧
    ∃ z, Q.M = k * f z

/-- The geometric properties used from the cut and prism constructions.
The bodies X and Y are written in coordinates adapted to the cut.
The comparison of the slab integrals will follow by Fubini. -/
structure ParallelCuts (w : ℝ) (P : Bodies (j+1)) where
  l : ℝ
  r : ℝ
  b : ℝ
  X : Set (ℝ × Space j)
  Y : Set (ℝ × Space j)
  hx : IsCompact X
  hy : IsCompact Y
  cx : Convex ℝ X
  cy : Convex ℝ Y
  hi : ∀ t ∈ Ioo l r, ∃ y, (t,y) ∈ interior X ∧ (t,y) ∈ interior Y
  heights : l < r
  mass : 0 < b
  lower : ∀ t ∈ Ioo l r, b ≤ sectionArea X Y t 0
  facet : ∀ t ∈ Ioo l r, b < sectionArea X Y t 0 → G.MixedFacet w (sectionArea X Y t 0) (sectionArea X Y t)
  maximal : ∀ a c, a < c → Icc a c ⊆ Ioo l r → (∀ t ∈ Icc a c, b < sectionArea X Y t 0) →
    ∀ z : Space j, volume.real (slab X a c ∩ shift (0,z) (slab Y a c)) ≤
      volume.real (slab X a c ∩ shift (0,(0 : Space j)) (slab Y a c))
  prism : (∀ t ∈ Ioo l r, sectionArea X Y t 0 = b) →
    ∃ (Q : Bodies j) (H : ℝ), G.sectionPair j P Q H ∧
      (volume.real Q.K ≤ H ∨ volume.real Q.L ≤ H)

theorem sections_constant {w ω : ℝ} {P : Bodies (j+1)}
    (cuts : G.ParallelCuts w P) (hω : ω < 1) (hs : (G.data w).SliceBound w j ω) :
    ∀ t ∈ Ioo cuts.l cuts.r, sectionArea cuts.X cuts.Y t 0 = cuts.b := by
  intro t ht
  refine le_antisymm (le_of_not_gt ?_) (cuts.lower t ht)
  intro h
  obtain ⟨P', Q, k, hp, hk, hq, z, hz⟩ := cuts.facet t ht h
  have hgain : sectionArea cuts.X cuts.Y t 0 < sectionArea cuts.X cuts.Y t z := by
    have hlt := (show k * sectionArea cuts.X cuts.Y t 0 ≤ ω * Q.M from hs P' hp Q _ hq).trans_lt
      (mul_lt_of_lt_one_left Q.posM hω)
    rw [hz] at hlt
    exact lt_of_mul_lt_mul_left hlt hk.le
  have hcont := sectionArea_continuousOn cuts.hx cuts.hy cuts.cx cuts.cy cuts.hi
  obtain ⟨a, c, ha, hc, hi, hb, hi'⟩ := slab_gain ht (hcont 0) (hcont z) h hgain
  have hslab := cuts.maximal a c (ha.trans hc) hi hb z
  rw [slab_volume cuts.hx cuts.hy (ha.trans hc).le,
    slab_volume cuts.hx cuts.hy (ha.trans hc).le] at hslab
  exact (not_lt_of_ge hslab) hi'

/-- If one of the measures lies on a line, it suffices to construct the
cuts certifying the two geometric cases. Neither case assumes exclusion. -/
def CutConstruction (w : ℝ) : Prop :=
  ∀ j, 2 ≤ j → (G.data w).D (j+1) < 1 →
    ∀ P : Bodies (j+1), (G.data w).Minimizer w (j+1) P →
      G.line (j+1) P → Nonempty (G.ParallelCuts w P)

theorem exclusion_of_cuts {w : ℝ} (h : G.CutConstruction w) : (G.data w).Exclusion w := by
  intro j hj hsub ω _ hω hs P hp hline
  obtain ⟨cuts⟩ := h j hj hsub P hp hline
  obtain ⟨Q, H, hq, hQ⟩ := cuts.prism (G.sections_constant cuts hω hs)
  have hlow : Q.M ≤ H := hQ.elim (Q.max_le.1.trans ·) (Q.max_le.2.trans ·)
  exact (not_lt_of_ge hlow) ((show H ≤ ω * Q.M from hs P hp Q H hq).trans_lt
    (mul_lt_of_lt_one_left Q.posM hω))

end Geometry
end Dar
