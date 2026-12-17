module

public import Dar.PrekopaAffine
public import Dar.PrekopaBound

@[expose] public section

/-!
# Weighted exterior powers on a convex domain

For a positive definite affine field and a positive log-concave
scalar density, each exterior power has a positive definite marginal
satisfying the matrix Prékopa inequality. All conditions are local
to the bounded open convex domain of integration.
-/

open Set MeasureTheory
open scoped RealInnerProductSpace

namespace Dar.Prekopa

variable {V X Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y]
  {O : Set (X × Y)} {R : X × Y →ᴬ[ℝ] Operator V} {Q : X × Y → ℝ}

theorem Interior.marginal_positive {g : X × Y → Operator V}
    {D : X × Y → First (X × Y) V} {H : X × Y → Second (X × Y) V}
    (h : Interior O O g D H) {x : X} (hx : x ∈ Prod.fst '' O)
    (hi : IntegrableOn (fun t => g (x,t)) (fiber O x)) :
    (marginal O g x).IsPositive := by
  refine (ContinuousLinearMap.isPositive_iff _).mpr ⟨?_,?_⟩
  · have he (v : V) : IntegrableOn (fun t => g (x,t) v) (fiber O x) :=
      (ContinuousLinearMap.apply ℝ V v).integrable_comp hi
    intro v w
    change ⟪marginal O g x v,w⟫ = ⟪v,marginal O g x w⟫
    rw [marginal,ContinuousLinearMap.integral_apply hi,ContinuousLinearMap.integral_apply hi,
      real_inner_comm w _,← integral_inner (𝕜 := ℝ) (he v),← integral_inner (𝕜 := ℝ) (he w)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (h.fiber_open x).measurableSet] with t ht
    exact (real_inner_comm _ _).trans ((h.nakano _ ht).positive.isSymmetric v w)
  · intro v
    by_cases hv : v = 0
    · simp [hv]
    exact (h.marginal_definite hx hi _ hv).le

noncomputable def weighted (k : ℕ) (Q : X × Y → ℝ) (R : X × Y →ᴬ[ℝ] Operator V) (z : X × Y) :=
  Q z • wedge k (R z)

theorem weighted_integrable (k : ℕ) (R : X × Y →ᴬ[ℝ] Operator V)
    (ho : IsOpen O) (hk : IsCompact (closure O)) (hq : ContDiffOn ℝ 2 Q O)
    (hpq : ∀ z ∈ O, 0 < Q z) (hl : ConcaveOn ℝ O (Real.log ∘ Q)) (x : X) :
    IntegrableOn (fun t => weighted k Q R (x,t)) (fiber O x) :=
  log_fiber_integrable ho hk hq hpq hl ((wedge_smooth k).continuous.comp R.continuous) x

theorem affine_marginal (k : ℕ) (ho : IsOpen O) (hc : Convex ℝ O) (hk : IsCompact (closure O))
    (hR : ∀ z ∈ O, (R z).IsPositive) (hd : ∀ z ∈ O, Definite (R z))
    (hq : ContDiffOn ℝ 2 Q O) (hpq : ∀ z ∈ O, 0 < Q z) (hl : ConcaveOn ℝ O (Real.log ∘ Q))
    {x : X} (hx : x ∈ Prod.fst '' O) :
    (marginal O (weighted k Q R) x).IsPositive ∧ Definite (marginal O (weighted k Q R) x) := by
  obtain ⟨D,H,h⟩ := affine_exterior ho hc hk hR hd k
  obtain ⟨D',H',h'⟩ := h.scalar hq hpq hl
  have hi := weighted_integrable k R ho hk hq hpq hl x
  exact ⟨h'.marginal_positive hx hi,h'.marginal_definite hx hi⟩

variable [FiniteDimensional ℝ X]

theorem affine_prekopa (k : ℕ) (ho : IsOpen O) (hc : Convex ℝ O) (hk : IsCompact (closure O))
    (hR : ∀ z ∈ O, (R z).IsPositive) (hd : ∀ z ∈ O, Definite (R z))
    (hq : ContDiffOn ℝ 2 Q O) (hpq : ∀ z ∈ O, 0 < Q z) (hl : ConcaveOn ℝ O (Real.log ∘ Q))
    {x y : X} (hx : x ∈ Prod.fst '' O) (hy : y ∈ Prod.fst '' O)
    {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (v : ↥(⋀[ℝ]^k V)) :
    GeometricMean.mean p (fun z => ⟪marginal O (weighted k Q R) x z,z⟫)
      (fun z => ⟪marginal O (weighted k Q R) y z,z⟫) v ≤
      ⟪marginal O (weighted k Q R) ((1-p) • x+p • y) v,v⟫ := by
  obtain ⟨D,H,h⟩ := affine_exterior ho hc hk hR hd k
  obtain ⟨D',H',h'⟩ := h.scalar hq hpq hl
  have hi := weighted_integrable k R ho hk hq hpq hl
  exact h'.prekopa hx hy hp (hi _) (hi _) (hi _) v

end Dar.Prekopa
