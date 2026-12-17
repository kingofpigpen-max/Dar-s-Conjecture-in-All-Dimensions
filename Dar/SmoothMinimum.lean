module

public import Dar.SmoothFamily
public import Dar.ActionCompact
public import Dar.PlanarSummand

@[expose] public section

/-!
# The smooth comparison in terms of the joint measure
-/

open Set ConvexBody TopologicalSpace Module MeasureTheory TauCeti
open scoped RealInnerProductSpace Pointwise ENNReal Manifold
namespace Dar.Boundary.Smoothing
open Competitor Vanishing Forms.Projective Forms.Projective.Pole

variable {n : ℕ} [NeZero n] [Fact (finrank ℝ (E n) = n-1+1)]

/-- Lower stability on compact subsets, allowing a collar inside the
open set on which the weight is positive. -/
def LowerStable (Z X : ConvexBody (E n)) (t : ℝ) : Prop :=
  ∀ {A : Opens (U n)} {k : ℕ} (hk : 1 ≤ k), k ≤ n-3 →
    ∀ (φ : Module.Dual ℝ (singularGroup k A))
      {f : U n → ℝ}, Continuous f →
    ∀ {S J : Set (U n)}, IsCompact S → IsCompact J → S ⊆ interior J → J ⊆ A →
      (∀ u ∈ J, 0 < f u) → ∀ b : ℝ, 0 < b → ENNReal.ofReal b < minimum Z X f S hk φ →
      ∃ ε : ℝ, 0 < ε ∧ ∀ (X' : ConvexBody (E n)) (t' : ℝ) (g : U n → ℝ),
        dist X' X < ε → 0 < t' → |t'-t| < ε →
        Continuous g → (∀ u, |g u - f u| < ε) →
        (X'+t' • unitBall n).IsC2Plus → SmoothAway (X'+t' • unitBall n).innerSupportFun →
        ENNReal.ofReal b ≤ minimum (X'+t' • unitBall n) X' g J hk φ

section
variable {m : ℕ} [Fact (finrank ℝ (E (m+1+1)) = m+1+1)]

def SmoothEstimate (o : Orientation ℝ (E (m+1+1)) (Fin (m+1+1))) : Prop :=
  ∀ {A : Opens (U (m+1+1))} {H Z : E (m+1+1) → ℝ},
    Support H → Support Z → SmoothAway H → SmoothAway Z →
    (∀ u, 0 < onSphere (Z-H) u → u ∈ A) →
    (∀ u, onSphere (Z-H) u = 0 → mfderiv (𝓡 (m+1)) 𝓘(ℝ, ℝ) (onSphere (Z-H)) u ≠ 0) →
    ∀ {k : ℕ}, k+1 ≤ (m+1+1)-3 → ∀ {S : Set (U (m+1+1))}, IsCompact S →
      (∀ u ∈ S, 0 < onSphere (Z-H) u) →
    ∃ T : Set (U (m+1+1)), IsCompact T ∧ S ⊆ T ∧
      (∀ u ∈ T, 0 < onSphere (Z-H) u) ∧
      ∀ η : closedForms (𝓡 (m+1)) A (k+1),
        normalMinimum o (Z-H) Z S (periodMap A m k η) ≤
          ENNReal.ofReal (normalAction o (Z-H) H T (normalVector η))

variable {k : ℕ} {o : Orientation ℝ (E (m+1+1)) (Fin (m+1+1))}
  {A : Opens (U (m+1+1))} {H Z Y X : ConvexBody (E (m+1+1))} {t s : ℝ}
  {S : Set (U (m+1+1))}

local instance : Fact (finrank ℝ (E (m+1+1)) = (m+1+1)-1+1) :=
  ⟨by rw [finrank_euclideanSpace,Fintype.card_fin]; omega⟩

set_option maxHeartbeats 1000000 in
theorem smooth_comparison (h : SmoothEstimate o)
    (hs : 0 < s) (hH : H = Y+s • unitBall (m+1+1)) (ht : 0 < t)
    (hZ : Z = X+t • unitBall (m+1+1)) (h₁ : H.IsC2Plus) (h₂ : Z.IsC2Plus)
    (hd : SmoothAway H.innerSupportFun) (he : SmoothAway Z.innerSupportFun)
    (hA : ∀ u, 0 < gap H Z u → u ∈ A)
    (hr : ∀ u, onSphere (Z.innerSupportFun-H.innerSupportFun) u = 0 →
      mfderiv (𝓡 (m+1)) 𝓘(ℝ, ℝ) (onSphere (Z.innerSupportFun-H.innerSupportFun)) u ≠ 0)
    (hk : k+1 ≤ (m+1+1)-3) (hS : IsCompact S) (hi : ∀ u ∈ S, 0 < gap H Z u)
    (η : closedForms (𝓡 (m+1)) A (k+1)) :
    ∃ T : Set (U (m+1+1)), IsCompact T ∧ (∀ u ∈ T, 0 < gap H Z u) ∧
      minimum Z X (gap H Z) S (Nat.succ_pos k) (periodMap A m k η) ≤
        ENNReal.ofReal (action H Y (fun u => (gap H Z u)^(k+2)) T (normalVector η)) := by
  obtain ⟨T,hT,-,hp,hm⟩ := h (positive_support h₁ hd) (positive_support h₂ he) hd he hA hr hk hS hi
  have hfull (K W : ConvexBody (E (m+1+1))) {d : ℝ} (hd' : 0 < d)
      (he' : K = W+d • unitBall (m+1+1)) : (interior (K : Set (E (m+1+1)))).Nonempty := by
    rw [he',add_comm W]
    exact Ellipsoid.full_add (by
      rw [coe_smul,interior_smul₀ hd'.ne']
      exact ⟨_,0,zero_mem_interior_unitBall _,rfl⟩) _
  refine ⟨T,hT,hp,?_⟩
  have h' := hm η
  unfold normalMinimum at h'
  simp_rw [normalAction_eq_action o h₂ ht hZ (hfull _ _ ht hZ) hS.measurableSet,
    normalAction_eq_action o h₁ hs hH (hfull _ _ hs hH) hT.measurableSet] at h'
  exact h'

end
end Dar.Boundary.Smoothing
