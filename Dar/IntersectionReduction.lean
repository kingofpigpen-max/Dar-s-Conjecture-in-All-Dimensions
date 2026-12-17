module

public import Dar.IntersectionComparison
public import Dar.ChartReduction

@[expose] public section

/-!
# Local monotonicity for a regularized pair

The compact set on the right is a closed higher level. It is chosen
independently of the representative of the prescribed periods.
-/

open Set ConvexBody Module TauCeti TopologicalSpace
open scoped Pointwise Manifold ENNReal

namespace Dar
open Boundary Competitor Perturbed Vanishing

variable {n : ℕ} [NeZero n] {w ε : ℝ} {K₀ L₀ A B : ConvexBody (E n)} {s t : ℝ}

theorem local_of_estimates (hn : 4 ≤ n)
    (H : ∀ [Fact (finrank ℝ (E n) = n-1+1)], Boundary.Intersection.Estimates n)
    (P : RegularPair w ε K₀ L₀) (hs : 0 < s) (he : P.K = A+s • unitBall n)
    (ht : 0 < t) (hf : P.L = B+t • unitBall n) : P.LocalMonotonicity A B := by
  let : Fact (finrank ℝ (E n) = n-1+1) :=
    ⟨by rw [finrank_euclideanSpace,Fintype.card_fin,Nat.sub_add_cancel (NeZero.pos n)]⟩
  intro o ho k hk hk' _ γ hγ φ S δ hδ
  have hD : P.normalDomain o γ = Boundary.Intersection.domain P.K P.C o (1+γ) := by
    ext u
    exact RegularPair.levelGap_pos.symm
  have hn' : 2 ≤ n := by omega
  obtain ⟨J,hJ,hsub,hbound⟩ := H.local hn' P.inter P.contacts.inside
    (Boundary.Intersection.edge_null P hn') hs he ht hf ho (by linarith : 1 ≤ 1+γ)
    hk hk' hD φ S.property.1 S.property.2 hδ
  refine ⟨⟨J,hJ,hsub⟩,?_⟩
  rintro _ ⟨η,hη,rfl⟩
  refine le_trans ?_ (hbound η hη)
  unfold Smoothing.minimum
  refine le_iInf fun ξ => ?_
  let W := P.smoothCosts A B o γ hk
  let v : W.fields φ := ⟨normalVector ξ.val,ξ.val,ξ.property,rfl⟩
  exact iInf_le (fun z : W.fields φ => W.K S z.val) v

theorem Remaining.of_approximation
    (h : ∀ {n : ℕ} [NeZero n] [Fact (finrank ℝ (E n) = n-1+1)],
      4 ≤ n → Boundary.Intersection.Estimates n) : Remaining := by
  apply Remaining.of_forms
  intro n _ w ε K₀ L₀ A B s t P hn _ _ _ hs he ht hf
  exact local_of_estimates hn (fun [_] => h hn) P hs he ht hf

end Dar
