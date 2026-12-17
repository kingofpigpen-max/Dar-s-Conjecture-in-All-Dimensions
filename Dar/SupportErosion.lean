module

public import Dar.SmoothMinimum

@[expose] public section

/-!
# Localizing the smooth comparison

Remove a small ball summand from the second body. This leaves a fixed
compact set containing the positive levels for all sufficiently close
approximations of the first body. The precision of that last
approximation may therefore depend on the chosen test form.
-/

open Set Metric ConvexBody TopologicalSpace Module MeasureTheory TauCeti Filter Topology
open scoped RealInnerProductSpace Pointwise ENNReal Manifold
namespace Dar.Boundary.Smoothing
open Competitor Vanishing Forms.Projective Forms.Projective.Pole

variable {n k : ℕ} [NeZero n] {s t : ℝ} {Y X : ConvexBody (E n)}

omit [NeZero n] in
theorem gap_parallel (Y X : ConvexBody (E n)) (hs : 0 ≤ s) (ht : 0 ≤ t) (u : U n) :
    gap (Y+s • unitBall n) (X+t • unitBall n) u = gap Y X u + (t-s) := by
  simp only [gap,innerSupportFun_add,innerSupportFun_smul hs,innerSupportFun_smul ht,
    innerSupportFun_unitBall,mem_sphere_zero_iff_norm.mp u.property,mul_one]
  ring

theorem action_weight_mono (hn : 2 ≤ n) (hs : 0 < s)
    (hi : (interior (↑(Y+s • unitBall n) : Set (E n))).Nonempty)
    {f g : U n → ℝ} (hf : Continuous f) (hg : Continuous g)
    {D T : Set (U n)} (hD : IsOpen D) (hT : IsCompact T) (ht : T ⊆ D)
    (hle : ∀ u ∈ T, f u ≤ g u) {ω : U n → Blade n k} (hw : ContinuousOn ω D) :
    action (Y+s • unitBall n) Y f T ω ≤ action (Y+s • unitBall n) Y g T ω := by
  obtain ⟨w,hc,he⟩ := extend_blade hT hD ht hw
  rw [← action_congr _ _ f hT.measurableSet he,← action_congr _ _ g hT.measurableSet he]
  apply integral_mono_ae (action_integrable hn hs rfl hi hf hc).integrableOn
    (action_integrable hn hs rfl hi hg hc).integrableOn
  filter_upwards [ae_restrict_of_ae (curvature_positive_ae_joint hn hs hi k),
    ae_restrict_mem (hT.measurableSet.preimage measurable_fst)] with z hz ht'
  exact mul_le_mul_of_nonneg_right (hle _ ht') (hz.2 _)

omit [NeZero n] in
theorem eroded_gap (hs : 0 < s) (ht : 0 < t) {d : ℝ} (hd : 0 < d) (hdt : d < t)
    {X' Y' : ConvexBody (E n)} (hx : dist X' X < d/4) (hy : dist Y' Y < d/4) (u : U n) :
    let f := gap (Y+s • unitBall n) (X+t • unitBall n)
    let g := gap (Y'+s • unitBall n) (X'+(t-d) • unitBall n)
    f u - 2*d < g u ∧ g u < f u-d/2 := by
  have h := abs_le.mp (gap_change Y' X' Y X hs.le (sub_nonneg.mpr hdt.le) u)
  dsimp only
  rw [gap_parallel Y X hs.le ht.le]
  constructor <;> linarith

section
variable {m : ℕ} [Fact (finrank ℝ (E (m+1+1)) = m+1+1)]
  {o : Orientation ℝ (E (m+1+1)) (Fin (m+1+1))}
  {A : Opens (U (m+1+1))} {H Z B C : ConvexBody (E (m+1+1))}
  {S : Set (U (m+1+1))}

local instance : Fact (finrank ℝ (E (m+1+1)) = (m+1+1)-1+1) :=
  ⟨by rw [finrank_euclideanSpace,Fintype.card_fin]; omega⟩

set_option maxHeartbeats 1600000 in
theorem transfer_lower (h : SmoothEstimate o)
    (hs : 0 < s) (hH : H = B+s • unitBall (m+1+1)) (ht : 0 < t)
    (hZ : Z = C+t • unitBall (m+1+1)) (hi : (0 : E (m+1+1)) ∈ interior (H : Set _))
    (hl : LowerStable Z C t) (hA : ∀ u, 0 < gap H Z u → u ∈ A)
    (hk : k+1 ≤ (m+1+1)-3) (φ : Module.Dual ℝ (singularGroup (k+1) A))
    (hS : IsCompact S) (hp : ∀ u ∈ S, 0 < gap H Z u)
    {b : ℝ} (hb : 0 < b)
    (hb' : ENNReal.ofReal b < minimum Z C (gap H Z) S (Nat.succ_pos k) φ) :
    ∃ T : Set (U (m+1+1)), IsCompact T ∧ S ⊆ T ∧ (∀ u ∈ T, 0 < gap H Z u) ∧
      ∀ η : closedForms (𝓡 (m+1)) A (k+1), periodMap A m k η = φ →
        b ≤ action H B (fun u => (gap H Z u)^(k+2)) T (normalVector η) := by
  subst H Z
  let f := gap (B+s • unitBall (m+1+1)) (C+t • unitBall (m+1+1))
  have hf : Continuous f := gap_continuous _ _
  obtain ⟨J,hJ,hSJ,hpJ⟩ := exists_compact_between hS (isOpen_lt continuous_const hf) (show
    S ⊆ {u | 0 < f u} from fun _ hu => hp _ hu)
  have hJ' : ∀ u ∈ J, 0 < f u := fun u hu => hpJ hu
  obtain ⟨ε,hε,hle⟩ := hl (Nat.succ_pos k) hk φ hf hS hJ hSJ
    (fun u hu => hA _ (hJ' u hu)) hJ' b hb hb'
  obtain ⟨a,ha,ha'⟩ := hJ.exists_forall_le' hf.continuousOn hJ'
  obtain ⟨d,hd,hd'⟩ := exists_between (show 0 < min (ε/2) (min t (a/2)) by positivity)
  obtain ⟨hdε,ht',hda⟩ := (show d < ε/2 ∧ d < t ∧ d < a/2 by simpa only [lt_min_iff] using hd')
  obtain ⟨X',hx,hx'⟩ := exists_smooth C (show 0 < d/4 by positivity)
  let W := X'+(t-d) • unitBall (m+1+1)
  have hd₁ := sub_pos.mpr ht'
  have hw : W.IsC2Plus := parallel_positive hx hd₁
  obtain ⟨Y',hy,hy'⟩ := regular_approximation o B hs hw
  let T := {u | d/4 ≤ f u}
  let R := {u | d/2 ≤ f u}
  have hT : IsCompact T := (isClosed_le continuous_const hf).isCompact
  have hR : IsCompact R := (isClosed_le continuous_const hf).isCompact
  have hRT : R ⊆ interior T := by
    have ho : IsOpen {u | d/4 < f u} := isOpen_lt continuous_const hf
    have hsub : {u | d/4 < f u} ⊆ T := fun u hu => show d/4 ≤ f u from (show d/4 < f u from hu).le
    refine Subset.trans ?_ (interior_maximal hsub ho)
    intro u hu
    change d/2 ≤ f u at hu
    exact show d/4 < f u by linarith
  have hT' : ∀ u ∈ T, 0 < f u := fun u hu => lt_of_lt_of_le (by positivity : 0 < d/4) hu
  have hTA : T ⊆ A := fun u hu => hA _ (hT' u hu)
  refine ⟨T,hT,fun u hu => show d/4 ≤ f u by linarith [ha' u (interior_subset (hSJ hu))],
    hT',?_⟩
  intro η hη
  by_contra! hbad
  have hq : Continuous (fun u => (f u)^(k+2)) := hf.pow _
  have hq' : TendstoUniformly (fun _ : ℕ => fun u => (f u)^(k+2)) (fun u => (f u)^(k+2))
      atTop := by
    exact Metric.tendstoUniformly_iff.mpr fun _ h => Eventually.of_forall fun _ _ => by
      rwa [dist_self]
  have hpT : ∀ u ∈ T, 0 ≤ (f u)^(k+2) := fun _ hu => pow_nonneg (hT' _ hu).le _
  have hu := eventually_action_le (by omega) (by omega : k+1 ≤ m+1+1) hs hi hy hq
    (fun _ => hq) hq' hR hT hRT A.isOpen hTA (normalVector_continuous η) hpT
    (Eventually.of_forall fun _ => hpT) hbad
  obtain ⟨i,hYi,hbound,hfull⟩ := ((Metric.tendsto_nhds.mp hy (d/4) (by positivity)).and
    (hu.and (Convex.eventually_isOriginConvexBody_of_tendsto
      (hy.add (tendsto_const_nhds (x := s • unitBall (m+1+1)))) hi))).exists
  let H' := Y' i+s • unitBall (m+1+1)
  let g := gap H' W
  have hg : Continuous g := gap_continuous _ _
  have he (u : U (m+1+1)) : f u-2*d < g u ∧ g u < f u-d/2 :=
    eroded_gap hs ht hd ht' hx' hYi u
  have hga : ∀ u, 0 < g u → u ∈ A := fun u h => hA _ (by change 0 < f u; linarith [he u])
  have hgj : ∀ u ∈ J, 0 < g u := fun u hu => by linarith [ha' u hu,he u]
  obtain ⟨hh₁,hh₂,hr⟩ := hy' i
  obtain ⟨Q,hQ,hpQ,hc⟩ := smooth_comparison h hs rfl hd₁ rfl hh₂ hw hh₁
    (parallel_smooth hx hd₁) hga hr hk hJ hgj η
  have hQR : Q ⊆ R := fun u hu => by
    have h' : 0 < g u := hpQ u hu
    change d/2 ≤ f u
    linarith [he u]
  have htQ := hbound Q hQ.measurableSet hQR
  have hm := action_weight_mono (by omega) hs ⟨0,hfull.zero_mem_interior⟩ (hg.pow (k+2)) hq
    A.isOpen hQ (fun u hu => hga _ (hpQ u hu))
    (fun u hu => pow_le_pow_left₀ (hpQ u hu).le
      (show g u ≤ f u by linarith [he u]) _) (normalVector_continuous η)
  have hlow := hle X' (t-d) g (by linarith) hd₁ (by rw [abs_lt]; constructor <;> linarith)
    hg (fun u => by rw [abs_lt]; constructor <;> linarith [he u]) hw (parallel_smooth hx hd₁)
  rw [hη] at hc
  exact (not_lt_of_ge (hlow.trans hc)) ((ENNReal.ofReal_lt_ofReal_iff hb).mpr
    (hm.trans_lt htQ))

end
end Dar.Boundary.Smoothing
