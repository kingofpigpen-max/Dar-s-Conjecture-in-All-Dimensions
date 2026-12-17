module

public import Dar.SectionPullback

@[expose] public section

/-!
# Representation of a prescribed member of the segment
-/

open Set ConvexBody Filter Topology MeasureTheory
open scoped Pointwise RealInnerProductSpace NNReal ENNReal
namespace Dar.Boundary.Chart
open Competitor

variable {n j k : ℕ} {F : Frame n j} {K L M Y : ConvexBody (E n)}
  {s δ a : ℝ} {A : Set (U n)} {η : Measure (U n)} {u : U n}
  {f : U n × (ℝ × F.Vᗮ) → ℝ} {X : U n → CurvatureOp n k}

def Pulls (F : Frame n j) (K L : ConvexBody (E n)) (u : U n) (T : E n →ₗ[ℝ] E j) :=
  ∀ {a : ℝ} {Y : ConvexBody (E n)} {s : ℝ} {x : E n}, a ∈ Ioo (0:ℝ) 1 → 0 < s →
    blend K L a = Y+s • unitBall n → Good (blend K L a) Y u x →
    ∀ {k : ℕ} (v : Blade n k), ⟪curvature Y k x v,v⟫ =
      ⟪exteriorPower.map k (F.sectionShape u (shape Y x)).toLinearMap
        (exteriorPower.map k T v),exteriorPower.map k T v⟫

def Represents (F : Frame n j) (K L : ConvexBody (E n)) (u : U n)
    (f : U n × (ℝ × F.Vᗮ) → ℝ) (a : ℝ) (D : CurvatureOp n k) :=
  ((∀ z ∈ F.domain K L u, f (u,z) = 0) → D = 0) ∧
  ∀ (T : E n →ₗ[ℝ] E j) (B : ℝ × F.Vᗮ → E j →L[ℝ] E j), Pulls F K L u T →
    EqOn B (F.sample K L u) (F.domain K L u ∩ {z | F.Differentiated K L u z}) →
    ∀ v : Blade n k, ⟪D v,v⟫ =
      ∫ q in Prekopa.fiber (F.domain K L u) a, F.scalar f u (a,q) *
        ⟪exteriorPower.map k (B (a,q)).toLinearMap (exteriorPower.map k T v),
          exteriorPower.map k T v⟫

private theorem eval_integral {V Ω : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace Ω]
    {μ : Measure Ω} {H : Ω → V →L[ℝ] V} (hH : Integrable H μ) (v : V) :
    ⟪(∫ i, H i ∂μ) v,v⟫ = ∫ i, ⟪H i v,v⟫ ∂μ := by
  have hi : Integrable (fun i => H i v) μ :=
    (ContinuousLinearMap.apply ℝ V v).integrable_comp hH
  rw [ContinuousLinearMap.integral_apply hH,real_inner_comm,← integral_inner hi]
  exact integral_congr_ae (ae_of_all _ fun i => real_inner_comm _ _)

variable [NeZero n] [NeZero j] [IsFiniteMeasure η]

set_option maxHeartbeats 600000 in
theorem Site.represents (h : Site F K L A δ) (hn : 2 ≤ n) (hj : 2 ≤ j)
    (ha : a ∈ Ioo (0:ℝ) 1)
    (hs : 0 < s) (hk : blend K L a = Y+s • unitBall n)
    (hfull : ∀ u ∈ A, (interior (F.foot (K+L) u)).Nonempty)
    (hf : Site.Law F K L A η 0 f) (hx : CurvatureDensity η (blend K L a) Y k X) :
    ∀ᵐ u ∂η, u ∈ A → Represents F K L u f a (X u) := by
  classical
  obtain h₀ | ⟨u,hu⟩ := A.eq_empty_or_nonempty
  · simp [h₀]
  have hfull' (v) (hv : v ∈ A) := Frame.foot_full (hfull v hv) ha
  obtain ⟨q,hq⟩ := hfull' u hu
  obtain ⟨y,hy⟩ := (F.foot_mem _ u _).mp (interior_subset hq)
  have hi := (Frame.active_of_bundle hs hk hy (F.direction_pos (h.positive u hu)).1).full
  filter_upwards [h.forms hn hj ha hi hs hk rfl hfull' hf hx,
    h.regular_ae hn hj ha hi hs hk rfl hfull' hf] with v hv hd hv'
  obtain ⟨hint,heq⟩ := hv hv'
  rw [heq]
  have hzero (q : F.Vᗮ) (hz : f (v,a,q) = 0) : F.scalar f v (a,q) = 0 := by
    rw [Frame.scalar,hz,mul_zero]
  constructor
  · intro hz
    apply integral_eq_zero_of_ae
    filter_upwards with q
    rw [hzero q (if hq : (a,q) ∈ F.domain K L v then hz _ hq else hf.off _ _ hq)]
    apply ContinuousLinearMap.ext
    intro w
    rw [smul_apply,zero_smul]
    rfl
  intro T B ht hb ω
  have hm : MeasurableSet (Prekopa.fiber (F.domain K L v) a) :=
    (F.open_domain K L v).measurableSet.preimage (measurable_const.prodMk measurable_id)
  rw [eval_integral hint,← integral_indicator hm]
  apply integral_congr_ae
  filter_upwards [hd hv'] with q hq
  by_cases hz : q ∈ Prekopa.fiber (F.domain K L v) a
  · rw [indicator_of_mem hz,smul_apply,real_inner_smul_left]
    rcases (hf.nonneg v (a,q)).eq_or_lt with h0 | hp
    · rw [hzero q h0.symm,zero_mul,zero_mul]
    have hg := hq hz hp
    obtain ⟨h₁,h₂⟩ := hg.operator_eq hs hk (K := K) (L := L) (a := a) rfl
    rw [hb ⟨hz,h₁⟩,Frame.sample,h₂,ht ha hs hk hg]
  rw [indicator_of_notMem hz,hzero q (hf.off _ _ hz),smul_apply,
    real_inner_smul_left,zero_mul]

end Dar.Boundary.Chart
