module

public import Dar.FieldCutoff

@[expose] public section

/-!
# Reduction of lower stability to regularization on a fixed collar

The cutoff and the comparison constant are chosen before taking a
sequence of competitors. The unweighted energy needed on the collar
is controlled by its positive minimum weight.
-/

open Set Metric ConvexBody TopologicalSpace Module MeasureTheory TauCeti Filter Topology
open scoped RealInnerProductSpace Pointwise ENNReal Manifold ContDiff
namespace Dar.Boundary.Smoothing
open Competitor Vanishing Forms.Projective.Pole

variable {n k : ℕ} [NeZero n] [Fact (finrank ℝ (E n) = n-1+1)]
  {A : Opens (U n)} {J S R : Set (U n)} {f : U n → ℝ}
  {s : ℝ} {Y : ConvexBody (E n)}

/-- The analytic regularization problem on a fixed compact collar. -/
def FieldRegularity (n : ℕ) [NeZero n] [Fact (finrank ℝ (E n) = n-1+1)] : Prop :=
  ∀ {A : Opens (U n)} {J R : Set (U n)} {q : U n → ℝ}
    (a : Weight A J q), J.Nonempty → IsCompact R → J ⊆ interior R → R ⊆ A →
    (∃ Q : E n → ℝ, ContDiff ℝ ∞ Q ∧ ∀ u : U n, q u = Q u.val) →
    ∀ {k : ℕ} (hk : 1 ≤ k), k ≤ n-3 →
    ∀ {Y : ConvexBody (E n)} {s : ℝ}, 0 < s →
    (0:E n) ∈ interior (↑(Y+s • unitBall n) : Set (E n)) →
    ∀ {X : ℕ → ConvexBody (E n)} {t : ℕ → ℝ},
    Tendsto X atTop (𝓝 Y) → Tendsto t atTop (𝓝 s) →
    ∀ (η : ℕ → closedForms (𝓡 (n-1)) A k) {M : ℝ}, 0 < M →
    (∀ᶠ i in atTop, (X i+t i • unitBall n).IsC2Plus ∧
      SmoothAway (X i+t i • unitBall n).innerSupportFun ∧
      action (X i+t i • unitBall n) (X i) (fun _ => 1) R (normalVector (η i)) ≤ M) →
    Regularizes a X t hk η

private theorem enlarge {b : ℝ} {m : ℝ≥0∞} (h : ENNReal.ofReal b < m) (k : ℕ) :
    ∃ c : ℝ, 1 < c ∧ ENNReal.ofReal (c^(k+1)*b) < m := by
  have hc : Continuous (fun c : ℝ => ENNReal.ofReal (c^(k+1)*b)) :=
    ENNReal.continuous_ofReal.comp ((continuous_id'.pow _).mul continuous_const)
  exact ((hc.tendsto 1).eventually (gt_mem_nhds (show ENNReal.ofReal ((1:ℝ)^(k+1)*b) < m
    from by simpa using h))).exists_gt

private theorem small_sequence (hk : 1 ≤ k) (φ : Module.Dual ℝ (singularGroup k A))
    {b : ℝ} (hb : 0 < b)
    (h : ∀ ε : ℝ, 0 < ε → ∃ (X : ConvexBody (E n)) (t : ℝ) (g : U n → ℝ),
      dist X Y < ε ∧ 0 < t ∧ |t-s| < ε ∧ Continuous g ∧ (∀ u, |g u-f u| < ε) ∧
      (X+t • unitBall n).IsC2Plus ∧ SmoothAway (X+t • unitBall n).innerSupportFun ∧
      minimum (X+t • unitBall n) X g R hk φ < ENNReal.ofReal b) :
    ∃ (X : ℕ → ConvexBody (E n)) (t : ℕ → ℝ) (g : ℕ → U n → ℝ)
      (η : ℕ → closedForms (𝓡 (n-1)) A k),
      Tendsto X atTop (𝓝 Y) ∧ Tendsto t atTop (𝓝 s) ∧ TendstoUniformly g f atTop ∧
      ∀ i, Continuous (g i) ∧ (X i+t i • unitBall n).IsC2Plus ∧
        SmoothAway (X i+t i • unitBall n).innerSupportFun ∧ periods (𝓡 (n-1)) A hk (η i) = φ ∧
        action (X i+t i • unitBall n) (X i) (fun u => g i u ^ (k+1)) R (normalVector (η i)) < b := by
  let d := fun i : ℕ => (1:ℝ) / ((i:ℝ)+1)
  have hd : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose X t g h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ using fun i => h (d i) (by unfold d; positivity)
  choose η hη using fun i => iInf_lt_iff.mp (h₇ i)
  refine ⟨X,t,g,fun i => (η i).val,?_,?_,?_,fun i =>
    ⟨h₃ i,h₅ i,h₆ i,(η i).property,(ENNReal.ofReal_lt_ofReal_iff hb).mp (hη i)⟩⟩
  · rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun i => (h₀ i).le) hd
  · rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun i => by rw [Real.dist_eq]; exact (h₂ i).le) hd
  · apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [hd.eventually (gt_mem_nhds hε)] with i hi u
    rw [dist_comm,Real.dist_eq]
    exact (h₄ i u).trans hi

set_option maxHeartbeats 1600000 in
theorem lower_stable (hn : 2 ≤ n) (hr : FieldRegularity n)
    (hs : 0 < s) (hi : (0:E n) ∈ interior (↑(Y+s • unitBall n) : Set (E n))) :
    LowerStable (Y+s • unitBall n) Y s := by
  intro A k hk hk' φ f hf S R hS hR hSR hRA hp b hb hmin
  have hne : S.Nonempty := by
    by_contra! he
    obtain ⟨ξ,hξ⟩ := periods_surjective (𝓡 (n-1)) A hk φ
    have h := hmin.trans_le (iInf_le _ ⟨ξ,hξ⟩)
    simp [he,action] at h
  obtain ⟨c,hc,hc'⟩ := enlarge hmin k
  obtain ⟨J,hJ,hSJ,hJR⟩ := exists_compact_between hS isOpen_interior hSR
  have hJR' : J ⊆ R := hJR.trans interior_subset
  obtain ⟨Q,δ,hQ,hδ,hQ₀,hQz,hQ₁,hQ₂⟩ := smooth_cutoff hf hS hSJ hR hJR' hp hc
  let F := fun u : U n => Q u.val
  let q := fun u : U n => F u ^ (k+1)
  have hF : Continuous F := hQ.continuous.comp continuous_subtype_val
  have a : Weight A J q :=
    ⟨hJ,hJR'.trans hRA,hF.pow _,fun u => pow_nonneg (hQ₀ u) _,fun u hu => by
      simp only [q,F,hQz u hu,zero_pow (Nat.succ_ne_zero k),Pi.zero_apply]⟩
  have hSR' := hSR.trans interior_subset
  have hm := minimum_monotone hn hs ⟨0,hi⟩ hk φ hS (hSR'.trans hRA) hf hF
    (fun u hu => (hp u (hSR' hu)).le) hQ₁
  by_contra! h
  obtain ⟨X,t,g,η,hX,ht,hg,hη⟩ := small_sequence hk φ hb h
  have hbd : ∀ᶠ i in atTop,
      action (X i+t i • unitBall n) (X i) (fun _ => 1) R (normalVector (η i)) ≤ b/δ^(k+1) ∧
      action (X i+t i • unitBall n) (X i) q univ (normalVector (η i)) ≤ c^(k+1)*b := by
    filter_upwards [Metric.tendstoUniformly_iff.mp hg δ hδ,ht.eventually (lt_mem_nhds hs),
      Convex.eventually_isOriginConvexBody_of_tendsto
        (hX.add (ht.smul (tendsto_const_nhds (x := unitBall n)))) hi] with i hgi ht' hi'
    have he := hQ₂ (g i) (fun u => by rw [← Real.dist_eq,dist_comm]; exact hgi u)
    have hδ' := pow_pos hδ (k+1)
    have hc₀ : 0 < c := zero_lt_one.trans hc
    obtain ⟨hgi',-,-,-,hb'⟩ := hη i
    have hW : (interior (↑(X i+t i • unitBall n) : Set (E n))).Nonempty :=
      ⟨0,hi'.zero_mem_interior⟩
    constructor
    · refine le_trans (action_dominated hn ht' hW continuous_const (hgi'.pow (k+1)) hR hRA
        (c:=(δ^(k+1))⁻¹) ?_ (η i)) ?_
      · intro u hu
        rw [← div_eq_inv_mul,le_div_iff₀ hδ',one_mul]
        exact pow_le_pow_left₀ hδ.le (he u hu).1 _
      · rw [div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left hb'.le (by positivity)
    · rw [a.localize hJR']
      refine le_trans (action_dominated hn ht' hW a.continuous (hgi'.pow (k+1)) hR hRA
        (c:=c^(k+1)) ?_ (η i)) (mul_le_mul_of_nonneg_left hb'.le (by positivity))
      intro u hu
      rw [Pi.pow_apply,←mul_pow]
      exact pow_le_pow_left₀ (hQ₀ u) (he u hu).2 _
  have hw := hr a (hne.mono (hSJ.trans interior_subset)) hR hJR hRA
    ⟨fun x => Q x ^ (k+1),hQ.pow _,fun _ => rfl⟩ hk hk' hs hi hX ht η
    (show 0 < b/δ^(k+1) by positivity) (hbd.mono fun i h' =>
      ⟨(hη i).2.1,(hη i).2.2.1,h'.1⟩)
  have hc₀ : 0 < c := zero_lt_one.trans hc
  have hl := hw.transfer hn (by omega) hs hi hX ht (φ:=φ) hS (f:=F) (fun _ _ => rfl)
    (show 0 ≤ c^(k+1)*b by positivity) (hbd.mono fun i h' => ⟨(hη i).2.2.2.1,h'.2⟩)
  exact (hc'.trans_le (hm.trans hl)).false

end Dar.Boundary.Smoothing
