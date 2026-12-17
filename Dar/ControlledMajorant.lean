module

public import Dar.ControlledDensity
public import Dar.GibbsCommon

@[expose] public section

/-!
# A common integrable majorant on the neighborhood
-/

open Set ConvexBody TopologicalSpace Module MeasureTheory TauCeti Filter Metric exteriorPower
open scoped ContDiff RealInnerProductSpace Pointwise NNReal Manifold Topology

namespace Dar.Boundary.Smoothing
open Competitor Vanishing Gibbs

noncomputable section

variable {n k : ℕ} [NeZero n] {K Y : ConvexBody (E n)} {x : E n}
  {r s t : ℝ} {Γ v : E n → E n} {M : ℝ≥0}
variable {J : Set (U n)} {A D : Opens (U n)} {W : Set (E n)}

namespace Neighborhood

variable (N : Neighborhood K v A D J)

theorem normal_mem (hi : (0:E n) ∈ interior (K : Set (E n))) (hs : 0 < s)
    (he : K = Y+s • unitBall n) {y : E n} (hy : y ∈ N.W) :
    normal K (Boundary.radial K y) ∈ N.B := by
  obtain ⟨u,hu,t,ht,h₁⟩ := N.annular y hy
  rw [normal_eq_of_bundle ⟨0,hi⟩ ⟨s,Y,hs,he⟩
    (normal_of_gradient hi hs he (N.a_pos.trans_le ht.1) h₁).2]
  exact hu

omit [NeZero n] in
theorem enclosing_band (hi : (0:E n) ∈ interior (K : Set (E n))) :
    ∃ b, N.r ≤ b ∧ N.W ⊆ gaugeBand K N.r b := by
  obtain ⟨B,hB⟩ := N.compact_W.exists_bound_of_continuousOn
    (continuous_gauge K.convex (mem_interior_iff_mem_nhds.mp hi)).continuousOn
  exact ⟨max N.r B,le_max_left _ _,fun y hy =>
    ⟨(N.away y hy).le,((Real.le_norm_self _).trans (hB y hy)).trans (le_max_right _ _)⟩⟩

theorem majorant (hn : 2 ≤ n) (hi : (0:E n) ∈ interior (K : Set (E n)))
    (hs : 0 < s) (he : K = Y+s • unitBall n)
    {f : U n → ℝ} (hf : Continuous f) (hp : ∀ u ∈ D, 0 < f u)
    {g : U n × E n → ℝ} (hg : IntegrableOn g (Prod.fst ⁻¹' N.B) (joint K)) (k : ℕ) :
    ∃ G : E n → ℝ, Measurable G ∧ (∀ y, 0 ≤ G y) ∧ Integrable G ∧
      ∀ᵐ y ∂volume, y ∈ N.W →
        let x := Boundary.radial K y
        let t := gauge (K : Set (E n)) y
        let u := normal K x
        g (u,x) / (f u)^(k+1) * (⟪u.val,x⟫/t^2)^k ≤ G y := by
  obtain ⟨b,hb,hb'⟩ := N.enclosing_band hi
  obtain ⟨R,hR,hxR⟩ := K.isCompact.isBounded.exists_pos_norm_le
  obtain ⟨m,hm,hfm⟩ := N.compact_B.exists_forall_le' hf.continuousOn
    (a:=0) (fun u hu => hp u (N.sub_B hu))
  obtain ⟨d,hd,hd₀,hd₁,hd₂⟩ := density_model hn hi N.compact_B hg
  have hK : (K : Set (E n)) ⊆ closedBall 0 R :=
    fun x hx => mem_closedBall_zero_iff.mpr (hxR x hx)
  have hI := (band_integral hn hi hs he N.r_pos hb hK hd hd₀ hd₁).1
  let c := (R/N.r^2)^k / m^(k+1)
  have hr := N.r_pos
  have hc : 0 < c := by unfold c; positivity
  refine ⟨fun y => c * onBand K N.r b d y,measurable_const.mul (onBand_measurable hi _ _ hd),
    fun y => mul_nonneg hc.le (indicator_nonneg (fun _ _ => hd₀ _) y),hI.const_mul c,?_⟩
  filter_upwards [ray_exception hn hi hs he hr hb hd₂] with y hy
  intro hw
  let x := Boundary.radial K y
  let u := normal K x
  let t := gauge (K : Set (E n)) y
  have hu : u ∈ N.B := N.normal_mem hi hs he hw
  have ht : N.r < t := N.away y hw
  have hn₀ : y ≠ 0 := by
    intro hy'
    have hh : 0 < gauge (K : Set (E n)) y := hr.trans ht
    simp [hy'] at hh
  have hx : x ∈ frontier (K : Set (E n)) := radial_mem_frontier hi hn₀
  have hh : ⟪u.val,x⟫ ≤ R :=
    (height_le_norm K x).trans (hxR _ (K.isClosed.frontier_subset hx))
  have h₁ : g (u,x) / f u^(k+1) ≤ d x / m^(k+1) :=
    div_le_div₀ (hd₀ _) (hy (hb' hw) hu) (by positivity) (pow_le_pow_left₀ hm.le (hfm u hu) _)
  have h₂ := div_le_div₀ hR.le hh (sq_pos_of_pos hr) (pow_le_pow_left₀ hr.le ht.le 2)
  have h₃ : 0 ≤ ⟪u.val,x⟫ / t^2 := div_nonneg (normal_inner_pos hi hx).le (sq_nonneg _)
  refine (mul_le_mul h₁ (pow_le_pow_left₀ h₃ h₂ k) (pow_nonneg h₃ k)
    (div_nonneg (hd₀ _) (by positivity))).trans_eq ?_
  rw [onBand,indicator_of_mem (hb' hw),Function.comp_apply]
  unfold c x
  ring

end Neighborhood

end
end Dar.Boundary.Smoothing
