module

public import Dar.CapConstraint
public import Dar.RankLimit

@[expose] public section

/-!
# A uniform translation estimate for small caps

If the estimate fails, the normalized pairs converge to another
minimizer. The limiting cylinder constraint places its first contact
measure in a strictly smaller subspace. This contradicts minimality
of the contact rank.
-/

open MeasureTheory Set Filter Topology ConvexBody
open scoped Pointwise RealInnerProductSpace

namespace Dar
open Competitor Cut Selection

variable {j r : ℕ} {w D : ℝ} (F : Configuration w j r)

include F in
theorem Configuration.rank_le_of_feasible {Q : Bodies (j+1)}
    {X Y Z : ConvexBody (E (j+1))} {σ τ : Measure (U (j+1))}
    {J : E (j+1) →L[ℝ] E (j+1)} {b : ℝ} (hq : (model.data w).Minimizer w (j+1) Q)
    (hpos : Position Q X Y Z) (hc : Contacts X Y Z σ τ) (hf : Feasible J σ b) :
    r ≤ Module.finrank ℝ (LinearMap.range J.toLinearMap) := by
  have := hc.finite
  have hsub : Submodule.span ℝ (Subtype.val '' σ.support) ≤ (LinearMap.ker J.toLinearMap)ᗮ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v,hv,rfl⟩
    exact hf.support v hv
  have he : Module.finrank ℝ (LinearMap.ker J.toLinearMap)ᗮ =
      Module.finrank ℝ (LinearMap.range J.toLinearMap) := by
    have h₁ := J.toLinearMap.finrank_range_add_finrank_ker
    have h₂ := Submodule.finrank_add_finrank_orthogonal (LinearMap.ker J.toLinearMap)
    omega
  refine (F.least Q hq).trans ?_
  rw [hpos.contactRank_eq_min (Nat.succ_pos j) model F.lower F.upper hq F.drop hc]
  exact (min_le_left _ _).trans ((Submodule.finrank_mono hsub).trans_eq he)

namespace Configuration

variable {u : ℕ → U (j+1)} {p : ℕ → Ioo (0 : ℝ) 1} {ε : ℕ → ℝ}

private theorem no_sequence
    (A : ∀ i, CutPiece F.selected.position (u i) (p i))
    (B : ∀ i, CutPiece F.selected.position (-(u i)) (other (p i)))
    (hu : ∀ i, (u i).val ∈ F.S) (hp : Tendsto (fun i => (p i).val) atTop (𝓝 0))
    (hε : ∀ i, 0 ≤ ε i) (h0 : Tendsto ε atTop (𝓝 0)) (hD : 0 ≤ D)
    (hq : ∀ i, mass F.μ (A i) ≤ D*(p i).val)
    (he : ∀ i, SmallError F.μ (A i) (B i) (ε i)) : False := by
  have hn := Nat.le_succ_of_le F.dim
  have hd : Tendsto (fun i => capError F.μ (A i) (B i) / (p i).val) atTop (𝓝 0) := by
    apply squeeze_zero _ _ h0
    · intro i
      exact div_nonneg (capError_nonneg hn F.lower F.upper F.selected.minimum F.contacts
        F.contacts.symm (A i) (B i)) (p i).property.1.le
    intro i
    apply (div_le_iff₀ (p i).property.1).mpr
    obtain ⟨x,hx⟩ := (A i).Z.nonempty
    change x ∈ ((A i).Z : Set (E (j+1))) at hx
    rw [(A i).inter] at hx
    obtain ⟨hx,y,hy,hy'⟩ := hx
    have h := he i x hx y hy
    rw [show x-y = (A i).z from sub_eq_of_eq_add hy'.symm] at h
    exact h
  have hlim := cap_limits hn F.lower F.upper F.selected.minimum F.contacts F.contacts.symm A B hd
  obtain ⟨φ,e,a,Q,X,Y,Z,hφ,hv,hm,hpos,hX,hY,d,hd',hball⟩ :=
    normalized_caps hn F.selected.minimum A hlim
  have hball' : ∀ᶠ i in atTop, Metric.ball (0 : E (j+1)) d ⊆
      (↑(a i +ᵥ (capBody F.selected.position.left_nonempty (u (φ i)) (p (φ i))).map
        (e i).toContinuousLinearMap) : Set (E (j+1))) := by
    filter_upwards [hball] with i hi
    rw [frame_inter] at hi
    rw [← (A (φ i)).left]
    exact hi.trans inter_subset_left
  obtain ⟨ψ,J,hψ,hJ,hlt⟩ := rank_limit F.S F.K F.selected.position.left_nonempty
    (u ∘ φ) (p ∘ φ) (fun i => hu (φ i)) (hp.comp hφ.tendsto_atTop) e a hd' hball'
  obtain ⟨σ,τ,hσ,_⟩ := hpos.contacts (Nat.succ_pos j)
  have hs : ∀ v ∈ F.μ.support, v.val ∈ F.S := fun v hv =>
    F.span.le (Submodule.subset_span (mem_image_of_mem _ hv))
  let θ := φ ∘ ψ
  have hθ : Tendsto θ atTop atTop := hφ.tendsto_atTop.comp hψ.tendsto_atTop
  have hf := limit_constraint (S := F.S) (ε := ε ∘ θ) (u := u ∘ θ) (p := p ∘ θ)
    (e := e ∘ ψ) (a := a ∘ ψ) hn F.lower F.upper F.selected.minimum F.contacts hs
    (fun i => A (θ i)) (fun i => B (θ i)) (fun i => hε (θ i)) (h0.comp hθ)
    (fun i => he (θ i)) hD (fun i => hq (θ i)) (fun i => hv (ψ i))
    (hX.comp hψ.tendsto_atTop) (hY.comp hψ.tendsto_atTop) (hlim.support.comp hθ)
    hJ hm hpos hσ
  exact hlt.not_ge (F.rank.le.trans (F.rank_le_of_feasible hm hpos hσ hf))

/-- Lemma A.1. Both the volume cutoff and the coefficient in the
conclusion may be taken to be the same positive number. -/
theorem small_cap (hD : 0 ≤ D) :
    ∃ b : ℝ, 0 < b ∧ ∀ (u : U (j+1)) (p : Ioo (0 : ℝ) 1),
      u.val ∈ F.S → p.val ≤ b →
      ∀ (A : CutPiece F.selected.position u p) (B : CutPiece F.selected.position (-u) (other p)),
      mass F.μ A ≤ D*p.val →
      ∃ x ∈ A.X, ∃ y ∈ A.Y, ⟪V ⟨0,F.contacts.inside⟩ F.μ u p,x-y-B.z⟫ < -(b*p.val) := by
  by_contra! h
  let ε (i : ℕ) := 1 / ((i:ℝ)+1)
  have he (i) : 0 < ε i := by unfold ε; positivity
  have hzero : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose u p hu hp A B hq hx using fun i => h (ε i) (he i)
  apply F.no_sequence (u := u) (p := p) A B hu
    (squeeze_zero (fun i => (p i).property.1.le) hp hzero) (fun i => (he i).le) hzero hD hq
  exact fun i x hx' y hy => neg_le.mp (hx i x hx' y hy)

end Configuration
end Dar
