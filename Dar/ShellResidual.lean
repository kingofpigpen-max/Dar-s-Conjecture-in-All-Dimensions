module

public import Dar.ShellIdentity
public import Dar.VectorResidual
public import Dar.RayRestriction

@[expose] public section

/-!
# A uniform mixed test for the Gibbs averages

The fixed smooth normal test is approximated on the moving annuli.
The resulting scale depends on the test and the allowance for the
pullbacks but is common to all bodies in the family.
-/

open Set ConvexBody TopologicalSpace Module MeasureTheory TauCeti Filter Metric exteriorPower
open scoped ContDiff RealInnerProductSpace Pointwise NNReal Manifold Topology

namespace Dar.Boundary.Smoothing
open Competitor Vanishing Gibbs

noncomputable section

variable {n k : ℕ} [NeZero n] [Fact (finrank ℝ (E n) = n-1+1)]
    {K Y : ConvexBody (E n)} {r R a b h s : ℝ}
    {A : Opens (U n)} {J B D : Set (U n)}

private theorem lift_data (hi : (0:E n) ∈ interior (K : Set (E n)))
    (hs : 0 < s) (he : K=Y+s • unitBall n)
    (ha : 0<a) (hR : 0<R) (ho : (K : Set (E n)) ⊆ closedBall 0 R) (hDA : D ⊆ A)
    (a₀ : A) (η : closedForms (𝓡 (n-1)) A k)
    {α : E n → Gibbs.Form n k} (heq : EqOn α (rayForm K a₀ η) (rayDomain K a b D)) :
    ∃ (Γ : E n → E n) (L : ℝ≥0), LipschitzWith L Γ ∧
      MapsTo Γ (rayDomain K a b D) (radialCone A) ∧
      EqOn α (weakPull Γ (pull a₀ η)) (rayDomain K a b D) := by
  obtain ⟨Γ,L,hL,hΓ⟩ := rayDomain_lift (b:=b) (D:=D) hi hs he ha hR ho
  refine ⟨Γ,L,hL,?_,?_⟩
  · intro y hy
    rw [(hΓ y hy).eq_of_nhds]
    exact rayDomain_cone hDA hy
  · intro y hy
    rw [heq hy,rayForm,weakPull,weakPull,(hΓ y hy).eq_of_nhds,
      (hΓ y hy).fderiv_eq]

namespace Family
variable {I : Type} [MetricSpace I] [CompactSpace I] {Z : I → ConvexBody (E n)}
    (P : Family Z r R) {q : U n → ℝ}

include P in
theorem residual (hn : 2 ≤ n) (hk : 1 ≤ k) (w : Weight A J q) (hB : IsCompact B)
    (hJB : J ⊆ interior B) (hDA : D ⊆ A) (a₀ : A)
    (ξ : closedForms (𝓡 (n-1)) A k) (G : ℝ) {δ : ℝ} (hδ : 0<δ) :
    ∃ h₀ : ℝ, 0<h₀ ∧ ∀ h ∈ Ioc 0 h₀, ∀ (i : I) {Y : ConvexBody (E n)} {s a b : ℝ},
      0 < s → Z i=Y+s • unitBall n → 0<a → Scale (Z i) A B D a b h →
      ∀ (η : closedForms (𝓡 (n-1)) A k) {α : E n → Gibbs.Form n k} {g : E n → ℝ},
        Controlled (Boundary.potential (Z i)) α g → (∫ y, g y) ≤ G →
        EqOn α (rayForm (Z i) a₀ η) (rayDomain (Z i) a b D) →
        (∫ z, q z.1 * ⟪curvature Y k z.2 (average (Boundary.potential (Z i)) h α z.1),
            normalVector ξ z.1⟫ ∂joint (Z i)) ≤
          (∫ z, mixed Y q η ξ z ∂joint (Z i)) + δ := by
  cases k with
  | zero => omega
  | succ k =>
  obtain ⟨L,hL⟩ := P.lipschitz
  obtain ⟨C,_,hC⟩ := P.charge hB
  obtain ⟨ε,hε,he⟩ := vector_residual_bound n k L L G C hδ
  obtain ⟨hc,hz⟩ := w.full_field ξ
  obtain ⟨M,_,hM⟩ := P.test hn hc hz hJB hε
  obtain ⟨d,hd,hd'⟩ := he M
  refine ⟨min d 1,lt_min hd zero_lt_one,?_⟩
  intro h hh i Y s a b hs hY ha σ η α g hα hg heq
  obtain ⟨Γ,N,hΓ,hU,hα'⟩ := lift_data (P.origin i) hs hY ha P.large (P.outside i) hDA a₀ η heq
  obtain ⟨f,hf,hf',hε'⟩ := hM i
  have hp := P.patch_compact i hB
  have hv : LipschitzWith L (fun y => ‖gradient (Boundary.potential (Z i)) y‖) :=
    LipschitzWith.of_dist_le_mul fun x y => (dist_norm_norm_le _ _).trans ((hL i).dist_le_mul x y)
  have ht := hd' (P.potential i) (hL i) (h:=h) ⟨hh.1,hh.2.trans (min_le_left _ _)⟩ hp
    (hC i h ⟨hh.1,hh.2.trans (min_le_right _ _)⟩) hv hΓ (radialCone_open (m:=n-1) A)
    hU σ.mix_mem (β:=pull a₀ η) (fun _ hx => (pull_smooth_cone a₀ η hx).contDiffWithinAt)
    (fun _ hx => pull_closed_cone a₀ η hx) hα hα' hg _ (shellField_measurable (P.origin i)
      hs hY hc) f hf hf' hε'
  rw [add_comm _ δ,← sub_le_iff_le_add,σ.residual_identity hn (P.origin i) hs hY hp.measurableSet
    (hJB.trans interior_subset) w a₀ η ξ hα heq]
  rw [Real.norm_eq_abs] at ht
  exact (le_abs_self _).trans ht

end Family
end
end Dar.Boundary.Smoothing
