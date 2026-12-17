module

public import Dar.BoundarySpeed

@[expose] public section

/-!
# The rate of decrease of maximum overlap

The two inequalities on supporting planes hold simultaneously.
We use their pointwise minimum as a majorant on the original
intersection, and then apply the two contact measures separately.
-/

open MeasureTheory Set Metric ConvexBody Filter Topology
open scoped RealInnerProductSpace Pointwise ENNReal

namespace Dar.Boundary
open Competitor Cut Perturbed

variable {n : ℕ} {K L C : ConvexBody (E n)} {F G : U n × E n → ℝ}
    {μ ν : Measure (U n)}

variable [NeZero n] {ρ ξ : Measure (U n × E n)}

theorem integrated_min (hn : 2 ≤ n) (hc : Contacts K L C μ ν)
    (hj : joint C = ρ + ξ) (hρ : ρ.map Prod.fst = μ) (hξ : ξ.map Prod.fst = ν)
    (hF : Test F) (hG : Test G) (a b d : E n) (t r : ℝ) :
    (∫ z, min (envelope K C F a a t r z) (envelope L C G b d t r z) ∂joint C) ≤
      -t * (cost ρ ξ F G (a,b) - (ρ.real univ + ξ.real univ) * r) := by
  let f := envelope K C F a a t r
  let g := envelope L C G b d t r
  have hi : (interior (C : Set (E n))).Nonempty := ⟨0,hc.inside⟩
  have h₁ : ρ ≤ joint C := (Measure.le_add_right le_rfl).trans_eq hj.symm
  have h₂ : ξ ≤ joint C := (Measure.le_add_left le_rfl).trans_eq hj.symm
  have hf : Continuous f := envelope_continuous K C hF _ _ _ _
  have hg : Continuous g := envelope_continuous L C hG _ _ _ _
  have hm : Integrable (fun z => min (f z) (g z)) (joint C) :=
    integrable_joint hn hi le_rfl (hf.min hg)
  rw [hj,integral_add_measure (hm.mono_measure h₁) (hm.mono_measure h₂)]
  apply le_trans (add_le_add
    (integral_mono (hm.mono_measure h₁) (integrable_joint hn hi h₁ hf) (fun _ => min_le_left _ _))
    (integral_mono (hm.mono_measure h₂) (integrable_joint hn hi h₂ hg) (fun _ => min_le_right _ _)))
  unfold f g
  rw [envelope_integral hn hc hF h₁ hρ,envelope_integral hn hc.symm hG h₂ hξ,cost]
  exact le_of_eq (by dsimp; ring)

theorem test_major (hn : 2 ≤ n) (hC : (interior (C : Set (E n))).Nonempty)
    (hF : Test F) {r : ℝ} (hr : 0 < r) {a : E n} (ha : ∀ x ∈ C, x+a ∈ K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {W : ConvexBody (E n)} {t : ℝ} {b : E n}, 0 < t →
      dist b a < δ → (∀ y ∈ W, y+b ∈ varySet K F t) →
      Major C W δ (envelope K C F a b t r) := by
  obtain ⟨δ,hδ,hu⟩ := test_radius K hF hr
  refine ⟨δ,hδ,?_⟩
  intro W t b ht hb hw
  filter_upwards [joint_mem hn hC] with z hz
  intro y hy hd
  have hv := hu (ha z.2 hz) (varySet_subset K hF ht.le (hw y hy)) hd hb z.1
  have hh := hw y hy z.1
  rw [inner_add_left] at hh
  unfold envelope h
  linarith only [hh,mul_le_mul_of_nonneg_left hv ht.le]

theorem Moving.rate (M : Moving K L F G) (hn : 2 ≤ n) (hc : Contacts K L C μ ν)
    (hj : joint C = ρ + ξ) (hρ : ρ.map Prod.fst = μ) (hξ : ξ.map Prod.fst = ν)
    (hF : Test F) (hG : Test G) {φ : ℕ → ℕ} {a z : E n}
    (hp : (a,a-z) ∈ positions K L C)
    (hz : Tendsto (fun i => M.z (φ i)) atTop (𝓝 z))
    (hl : Tendsto (fun i => -a +ᵥ M.W (φ i)) atTop (𝓝 C))
    {q : ℝ} (hq : q < cost ρ ξ F G (a,a-z) / n) :
    ∀ᶠ i in atTop, v (M.W (φ i)) ≤ 1 - M.t (φ i) * q := by
  let J := cost ρ ξ F G (a,a-z)
  have hn' : 0 < (n : ℝ) := by positivity
  have hq' : q * n < J := (lt_div_iff₀ hn').mp hq
  let m := ρ.real univ + ξ.real univ
  have hm : 0 ≤ m := add_nonneg measureReal_nonneg measureReal_nonneg
  let r := (J - q*n) / (m+1)
  have hr : 0 < r := div_pos (sub_pos.mpr hq') (by positivity)
  have hr' : q * n ≤ J - m*r := by
    have he : (m+1)*r = J - q*n := mul_div_cancel₀ _ (by positivity : m+1 ≠ 0)
    linarith
  have hi : (interior (C : Set (E n))).Nonempty := ⟨0,hc.inside⟩
  obtain ⟨s,hs,hs'⟩ := test_major (K := K) (a := a) hn hi hF hr (fun x hx => (hp x hx).1)
  obtain ⟨d,hd,hd'⟩ := test_major (K := L) (a := a-z) hn hi hG hr (fun x hx => (hp x hx).2)
  have hW (i : ℕ) : (interior (↑(-a +ᵥ M.W (φ i)) : Set (E n))).Nonempty := by
    rw [coe_vadd,interior_vadd]
    exact (M.full _).image _
  have htr := unit_transport hn (lt_min hs hd) hi hc.unit hW hl
  have hdist := Metric.tendsto_nhds.mp
    ((tendsto_const_nhds (x := a)).sub hz) d hd
  filter_upwards [htr,hdist] with i hti hdi
  let b := a-M.z (φ i)
  let t := M.t (φ i)
  let X := -a +ᵥ M.W (φ i)
  have ht : 0 < t := M.pos _
  have hx : Major C X s (envelope K C F a a t r) := by
    apply hs' ht (by simpa using hs)
    intro y hy
    rw [← SetLike.mem_coe,coe_vadd] at hy
    obtain ⟨x,hx,rfl⟩ := hy
    rw [show (-a +ᵥ x) + a = x by change -a+x+a=x; abel]
    exact M.left _ _ hx
  have hy : Major C X d (envelope L C G (a-z) b t r) := by
    apply hd' ht hdi
    intro y hy
    rw [← SetLike.mem_coe,coe_vadd] at hy
    obtain ⟨x,hx,rfl⟩ := hy
    rw [show (-a +ᵥ x) + b = x - M.z (φ i) by change -a+x+(a-M.z (φ i))=_; abel]
    exact M.right _ _ hx
  have hle := integrated_min hn hc hj hρ hξ hF hG a (a-z) b t r
  have hbound := (hti _ (integrable_joint hn hi le_rfl
    ((envelope_continuous K C hF a a t r).min
      (envelope_continuous L C hG (a-z) b t r))) (by
    filter_upwards [hx,hy] with w h₁ h₂
    exact fun y hy' hv => le_min (h₁ y hy' (lt_min_iff.mp hv).1)
      (h₂ y hy' (lt_min_iff.mp hv).2))).trans hle
  rw [v_vadd] at hbound
  apply le_of_mul_le_mul_left _ hn'
  change (n:ℝ) * (v (M.W (φ i)) - 1) ≤ -t * (J - m*r) at hbound
  change (n:ℝ) * v (M.W (φ i)) ≤ n * (1 - t*q)
  linarith only [hbound,mul_le_mul_of_nonneg_left hr' ht.le]

end Dar.Boundary
