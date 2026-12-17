module

public import Dar.CurvatureControl
public import Dar.RadialContact
public import Dar.PerturbedRolling

@[expose] public section

/-!
# Comparison on open sets of normals

On each compact subset the same exterior field occurs on both
boundaries. The constant in the comparison is independent of the
compact set and of the approximating field.
-/

open MeasureTheory Set ConvexBody Filter Topology TopologicalSpace
open scoped Pointwise RealInnerProductSpace ENNReal

namespace Dar.Boundary.RegularPair
open Competitor Perturbed Vanishing

variable {n k : ℕ} [NeZero n] {w ε b : ℝ} {K₀ L₀ A B : ConvexBody (E n)}
  {s t γ : ℝ} {o : E n} {P : RegularPair w ε K₀ L₀}

/-- The local quadratic integral against a measure on the normal bundle. -/
noncomputable def localEnergy (P : RegularPair w ε K₀ L₀) (o : E n) (γ : ℝ)
    (Y : ConvexBody (E n)) (μ : Measure (U n × E n)) (S : Set (U n))
    (ω : U n → Blade n k) : ℝ≥0∞ :=
  ENNReal.ofReal (∫ z in Prod.fst ⁻¹' S, (P.levelGap o γ z.1)^(k+1) *
    ⟪curvature Y k z.2 (ω z.1),ω z.1⟫ ∂μ)

/-- Simultaneous approximation of the two energies along a compact exhaustion. -/
def Approximation (P : RegularPair w ε K₀ L₀) (A B : ConvexBody (E n))
    (o : E n) (γ : ℝ) (k : ℕ)
    (F : Energies ((singular (U n)).group k (P.level o γ))) : Prop :=
  ∀ φ, ∀ x ∈ F.K φ, x < ⊤ → ∃ y ∈ F.L φ, ∃ u v : ℕ → ℝ≥0∞,
    Tendsto u atTop (𝓝 x) ∧ Tendsto v atTop (𝓝 y) ∧
    ∀ i, ∃ S : Set (U n), IsCompact S ∧ S ⊆ P.level o γ ∧
      ∃ ω : ℕ → U n → Blade n k, (∀ᶠ l in atTop, ContinuousOn (ω l) S) ∧
        Tendsto (fun l => P.localEnergy o γ A (joint P.K) S (ω l)) atTop (𝓝 (u i)) ∧
        Tendsto (fun l => P.localEnergy o γ B P.interiorArea S (ω l)) atTop (𝓝 (v i))

theorem Approximation.exhaust {F : Energies ((singular (U n)).group k (P.level o γ))}
    (ha : P.Approximation A B o γ k F) (hn : 2 ≤ n)
    (hs : 0 < s) (he : P.K = A+s • unitBall n) (ht : 0 < t) (hf : P.L = B+t • unitBall n)
    (hb : 1 < b) (hd : P.Dominates b A B k) :
    ∀ φ, ∀ x ∈ F.K φ, x < ⊤ → ∃ y ∈ F.L φ, Exhaustion b x y := by
  intro φ x hx hx'
  obtain ⟨y,hy,u,v,hu,hv,h⟩ := ha φ x hx hx'
  refine ⟨y,hy,u,v,hu,hv,fun i => ?_⟩
  obtain ⟨S,hS,hsub,ω,hω,hK,hL⟩ := h i
  refine ⟨_,_,hK,hL,?_⟩
  filter_upwards [hω] with l hl
  dsimp only [localEnergy]
  rw [← ENNReal.ofReal_mul (zero_le_one.trans hb.le)]
  exact ENNReal.ofReal_le_ofReal (hd.compact_energy hn hs he ht hf hS hsub hl)

/-- The open normal level as an object of the lattice of open subsets. -/
def normalDomain (P : RegularPair w ε K₀ L₀) (o : E n) (γ : ℝ) : Opens (U n) :=
  ⟨P.level o γ,P.level_open o γ⟩

/-- The analytic requirements on forms. The full-boundary estimate can
be used in constructing the simultaneous approximations. -/
def AnalyticData (P : RegularPair w ε K₀ L₀) (A B : ConvexBody (E n)) : Prop :=
  letI : Fact (Module.finrank ℝ (E n) = n-1+1) := ⟨by
    rw [finrank_euclideanSpace, Fintype.card_fin, Nat.sub_add_cancel (NeZero.pos n)]⟩
  ∀ N : C(U n,U n), IsRadialGauss (P.K : Set (E n)) N →
  ∀ o ∈ interior (P.C : Set (E n)), ∀ k, ∀ hk : 1 ≤ k, ∀ hkm : k ≤ n-1, k ≤ n-3 →
    (∃ C : ℝ, P.ControlsLeft C A B k) → ∀ γ : ℝ, 0 < γ →
    ∃ F : Energies ((singular (U n)).group k (P.level o γ)),
      (singular _).TestsNear k (P.level o γ) F ∧
      (∃ μ : Measure (gaussDomain N (P.normalDomain o γ)), IsFiniteMeasureOnCompacts μ ∧
        Nonempty (RadialEnergy N (P.normalDomain o γ) hk hkm μ F)) ∧
      (∀ φ, sInf (F.K φ) ≤ ENNReal.ofReal ((1+γ)^(n-1-k)) * sInf (F.L φ)) ∧
      P.Approximation A B o γ k F

theorem AnalyticData.comparison (h : P.AnalyticData A B) (hn : 4 ≤ n)
    (hw : 1/2 < w) (hw' : w < 1) (hε : 0 < ε) (hlower : SumLower n w)
    (hs : 0 < s) (he : P.K = A+s • unitBall n) (ht : 0 < t) (hf : P.L = B+t • unitBall n)
    (hb : 1 < b) (hd : ∀ k < n-1, P.Dominates b A B k) : P.Comparison b := by
  let : Fact (Module.finrank ℝ (E n) = n-1+1) := ⟨by
    rw [finrank_euclideanSpace, Fintype.card_fin, Nat.sub_add_cancel (NeZero.pos n)]⟩
  have hn' : 2 ≤ n := by omega
  obtain ⟨N,hN⟩ := radial_normal P.originK ⟨s,A,hs,he⟩
  obtain ⟨C,_,hC⟩ := P.curvature_control hn' hw hw' hε hlower hs he ht hf
  intro o ho k hk hkm γ hγ _
  have hlt : k < n-1 := by omega
  obtain ⟨F,hT,⟨μ,hμ,⟨R⟩⟩,hm,ha⟩ := h N hN o ho k hk hlt.le hkm ⟨C,hC k hlt⟩ γ hγ
  exact ⟨F,⟨R.period hN P.K.isCompact P.K.convex P.originK,hm,
    ha.exhaust hn' hs he ht hf hb (hd k hlt)⟩,hT⟩

end Dar.Boundary.RegularPair
