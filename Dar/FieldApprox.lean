module

public import Dar.FieldChoose

@[expose] public section

/-!
# Diagonal choice of representatives on varying bodies

On each body a sufficiently accurate representative preserves the
periods and both strict error margins. The accuracy on the common
compact set tends to zero along the selected subsequence.
-/

open Set Metric ConvexBody TopologicalSpace Module MeasureTheory TauCeti Filter Topology
open scoped RealInnerProductSpace Pointwise Manifold

namespace Dar.Boundary.Smoothing
open Competitor Vanishing

noncomputable section

variable {n k : ℕ} [NeZero n] [Fact (finrank ℝ (E n) = n-1+1)]
  {A : Opens (U n)} {J : Set (U n)} {q : U n → ℝ}
  {s : ℝ} {Y : ConvexBody (E n)} {X : ℕ → ConvexBody (E n)} {t : ℕ → ℝ}
  {η ξ : ℕ → closedForms (𝓡 (n-1)) A k} {v w : U n → Blade n k}

private theorem scale_dist {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (c : ℝ) (x y : V) : dist (c • x) (c • y) = ‖c‖ * dist x y := by
  rw [dist_smul₀]

omit [NeZero n] in
theorem Weight.diagonal (a : Weight A J q)
    {u : ℕ → U n → Blade n k} {L : C(U n,Blade n k)}
    (hu : TendstoUniformlyOn u L atTop J)
    (hd : ∀ᶠ i in atTop, ∀ x ∈ J, ‖normalVector (η i) x-u i x‖ ≤ tolerance i) :
    ∃ v : C(U n,Blade n k), Tendsto (fun i => a.field (η i)) atTop (𝓝 v) := by
  let v : C(U n,Blade n k) :=
    ⟨fun x => Real.sqrt (q x) • L x,a.continuous.sqrt.smul L.continuous⟩
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn a.continuous.sqrt.continuousOn
  refine ⟨v,ContinuousMap.tendsto_iff_tendstoUniformly.mpr (Metric.tendstoUniformly_iff.mpr ?_)⟩
  intro ε hε
  let d := ε/(|B|+1)/2
  have hd' : 0 < d := by unfold d; positivity
  filter_upwards [hd,Metric.tendstoUniformlyOn_iff.mp hu d hd',
    tolerance_zero.eventually (gt_mem_nhds hd')] with i hi hi' ht x
  change dist (Real.sqrt (q x) • L x) (Real.sqrt (q x) • normalVector (η i) x) < ε
  by_cases hx : x ∈ J
  · have hh : dist (u i x) (normalVector (η i) x) < d := by
      rw [dist_comm,dist_eq_norm]
      exact (hi x hx).trans_lt ht
    have ht' := (dist_triangle _ _ _).trans_lt (add_lt_add (hi' x hx) hh)
    refine lt_of_eq_of_lt (scale_dist (Real.sqrt (q x)) (L x) (normalVector (η i) x)) ?_
    refine (mul_le_mul_of_nonneg_right (((hB _ (mem_univ x)).trans (le_abs_self _)).trans
      (le_add_of_nonneg_right zero_le_one)) dist_nonneg).trans_lt ?_
    rw [show d+d = ε/(|B|+1) from add_halves _] at ht'
    rwa [mul_comm,← lt_div_iff₀ (by positivity)]
  · simp [show q x = 0 from a.zero hx,hε]

theorem ApproxRegularizes.regularizes {a : Weight A J q} {hk : 1 ≤ k}
    (h : ApproxRegularizes a X t hk η)
    (hn : 2 ≤ n) (_hk' : k ≤ n-1) (hs : 0 < s)
    (hi : (0:E n) ∈ interior (↑(Y+s • unitBall n) : Set (E n)))
    (hX : Tendsto X atTop (𝓝 Y)) (ht : Tendsto t atTop (𝓝 s)) :
    Regularizes a X t hk η := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C+1,?_⟩
  intro ξ ε hε
  obtain ⟨ψ,w,L,hψ,hw,he⟩ := hC ξ (ε/2) (half_pos hε)
  have hx := hX.comp hψ.tendsto_atTop
  have ht' := ht.comp hψ.tendsto_atTop
  have hp := Convex.eventually_isOriginConvexBody_of_tendsto
    (hx.add (ht'.smul (tendsto_const_nhds (x:=unitBall n)))) hi
  have hs' := ht'.eventually (lt_mem_nhds hs)
  obtain ⟨S,hS,hS'⟩ := eventually_iff_exists_mem.mp (he.and (hs'.and hp))
  have hchoose (i) (hsi : i ∈ S) :=
    choose_close a hk hn (hS' i hsi).2.1 ⟨0,(hS' i hsi).2.2.zero_mem_interior⟩
      (η (ψ i)) ξ (half_pos hε) (hS' i hsi).1.1 i
  choose! θ hθ hθ₁ hθ₂ hθ₃ using hchoose
  obtain ⟨v,hv⟩ := a.diagonal hw (η:=θ) (eventually_iff_exists_mem.mpr ⟨S,hS,hθ₁⟩)
  refine ⟨ψ,θ,v,hψ,hv,?_⟩
  filter_upwards [hS] with i hi'
  obtain ⟨_,h₁,h₂⟩ := (hS' i hi').1
  refine ⟨hθ i hi',(hθ₂ i hi').trans (add_le_add_left h₁ _),(hθ₃ i hi').trans ?_⟩
  exact (add_le_add_left h₂ _).trans_eq (by rw [add_assoc,add_halves])

end
end Dar.Boundary.Smoothing
