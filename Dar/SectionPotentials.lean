module

public import Dar.SectionRescale

@[expose] public section

/-!
# Compactness of the normalized potentials

An ultrafilter selects a common limit for any number of profiles.
Local boundedness and convexity give uniform convergence on compact
sets. The restricted gradients enjoy a horizontal quadratic estimate
with a constant independent of the scale.
-/

open Set Filter Topology MeasureTheory Metric
open scoped RealInnerProductSpace Pointwise NNReal

namespace Dar.Sections

variable {X ι : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] {D : Set X} {f : X → ℝ} {G : X → X} {E : Submodule ℝ X}
  {l : Filter ι} {h : ι → ℝ} {L : ι → X ≃L[ℝ] X} {α C : ℝ}

omit [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] in
theorem ultra_limit {Y : Type*} [TopologicalSpace Y] [Nonempty Y]
    {F : ι → X → Y} {u : Ultrafilter ι} {S : Set X}
    (hb : ∀ x ∈ S, ∃ K : Set Y, IsCompact K ∧ ∀ᶠ i in (u : Filter ι), F i x ∈ K) :
    ∃ g : X → Y, ∀ x ∈ S, Tendsto (fun i => F i x) (u : Filter ι) (𝓝 (g x)) := by
  have he (x : X) : ∃ y : Y, x ∈ S → Tendsto (fun i => F i x) (u : Filter ι) (𝓝 y) := by
    by_cases hx : x ∈ S
    · obtain ⟨K,hk,hf⟩ := hb x hx
      obtain ⟨y,_,hy⟩ := hk.ultrafilter_le_nhds' (u.map (fun i => F i x)) hf
      rw [Ultrafilter.coe_map] at hy
      exact ⟨y,fun _ => hy⟩
    exact ⟨Classical.arbitrary Y,fun h => (hx h).elim⟩
  choose g hg using he
  exact ⟨g,hg⟩

namespace Scale
variable (s : Scale l E D f G h L α C)
include s

theorem bounded_compact {K : Set X} (hk : IsCompact K) (ho : K ⊆ strip E α) :
    ∃ a : ℝ, 1 ≤ a ∧ ∀ᶠ i in l, ∀ z ∈ K, L i z ∈ D ∧ potential f h L i z ∈ Icc (0:ℝ) a := by
  obtain ⟨M,hM,hk'⟩ := hk.isBounded.subset_closedBall_lt 0 0
  obtain ⟨a,ha,hb⟩ := s.bounded M hM
  exact ⟨a,ha,hb.mono fun _ hi z hz => hi z (ho hz)
    (by simpa only [mem_closedBall,dist_zero_right] using hk' hz)⟩

theorem shrink_compact {K : Set X} (hk : IsCompact K) {W : Set X} (hw : W ∈ 𝓝 (0:X)) :
    ∀ᶠ i in l, ∀ z ∈ K, L i z ∈ W := by
  obtain ⟨M,hM,hk'⟩ := hk.isBounded.subset_closedBall_lt 0 0
  exact (s.shrink M hM W hw).mono fun _ hi z hz =>
    hi z (by simpa only [mem_closedBall,dist_zero_right] using hk' hz)

theorem local_lip {x : X} (hx : x ∈ strip E α) :
    ∃ r : ℝ, 0 < r ∧ ball x r ⊆ strip E α ∧ ∃ M : ℝ≥0,
      ∀ᶠ i in l, LipschitzOnWith M (potential f h L i) (ball x r) := by
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp ((open_strip E α).mem_nhds hx)
  let K := ball x r
  have hb : Bornology.IsBounded K := isBounded_ball
  obtain ⟨M,hM,hM'⟩ := hb.subset_closedBall_lt 0 0
  obtain ⟨a,ha,hf⟩ := s.bounded M hM
  refine ⟨r-r/2,by linarith,(ball_subset_ball (sub_le_self _ (half_pos hr).le)).trans hr',
    (2*a/(r/2)).toNNReal,?_⟩
  filter_upwards [hf,s.pos] with i hi hh
  have hb' (z : X) (hz : z ∈ K) := hi _ (hr' hz)
    (by simpa only [mem_closedBall,dist_zero_right] using hM' hz)
  have hc : ConvexOn ℝ K (potential f h L i) :=
    ((s.profile.convex.comp_linearMap (L i).toLinearEquiv.toLinearMap).subset
      (fun z hz => (hb' z hz).1) (convex_ball x r)).smul (inv_pos.mpr hh).le
  apply hc.lipschitzOnWith_of_abs_le (half_pos hr)
  intro z hz
  exact (abs_of_nonneg (hb' z hz).2.1).trans_le (hb' z hz).2.2

theorem uniform_potential [l.NeBot] {φ : X → ℝ}
    (ht : ∀ x ∈ strip E α, Tendsto (fun i => potential f h L i x) l (𝓝 (φ x))) :
    TendstoLocallyUniformlyOn (potential f h L) φ l (strip E α) := by
  apply Metric.tendstoLocallyUniformlyOn_iff.mpr
  intro ε hε x hx
  obtain ⟨r,hr,hr',M,hm⟩ := s.local_lip hx
  have h₀ : x ∈ ball x r := mem_ball_self hr
  let W := ball x r ∩ {y | (M:ℝ) * dist y x < ε/3}
  have hw : W ∈ 𝓝 x := inter_mem (ball_mem_nhds _ hr)
    ((isOpen_lt (continuous_const.mul (continuous_id.dist continuous_const)) continuous_const).mem_nhds
      (by simpa using (show 0 < ε / 3 by positivity)))
  refine ⟨W,mem_nhdsWithin_of_mem_nhds hw,?_⟩
  filter_upwards [hm,Metric.tendsto_nhds.mp (ht x hx) _ (show 0 < ε/3 by positivity)] with i hi hi' y hy
  have hy' : (M:ℝ) * dist y x < ε/3 := hy.2
  have hf : dist (φ y) (φ x) ≤ (M:ℝ)*dist y x :=
    le_of_tendsto ((ht y (hr' hy.1)).dist (ht x hx)) (hm.mono fun _ h => h.dist_le_mul y hy.1 x h₀)
  have he := hi.dist_le_mul y hy.1 x h₀
  refine (dist_triangle (φ y) (φ x) _).trans_lt ?_
  rw [dist_comm (φ x)]
  have h₁ := dist_triangle (potential f h L i y) (potential f h L i x) (φ x)
  linarith only [h₁,hi',hf,hy',he]

theorem horizontal_test :
    ∃ M : ℝ, 0 < M ∧ ∀ K : Set X, IsCompact K →
      ∀ᶠ i in l, ∀ x ∈ K, ∀ v : E, x+v.val ∈ K →
        potential f h L i x + ⟪horizontal E G h L i x,v⟫ ≤ potential f h L i (x+v.val) ∧
        potential f h L i (x+v.val) ≤
          potential f h L i x + ⟪horizontal E G h L i x,v⟫ + M * ‖v‖^2 := by
  obtain ⟨r,hr,hd,hg,m,hm⟩ := s.profile.regular
  refine ⟨m+1,by positivity,?_⟩
  intro K hk
  filter_upwards [s.round,s.pos,s.shrink_compact hk (closedBall_mem_nhds (0:X) hr)]
    with i hi hh hK x hx v hv
  let a := Real.sqrt (h i)
  have ha : 0 < a := Real.sqrt_pos.mpr hh
  have ha' : a^2 = h i := Real.sq_sqrt hh.le
  have he : L i (x+v.val) = L i x + a • v.val := by rw [map_add,hi.horizontal _ v.property]
  have hx' := hK x hx
  have hy' := hK _ hv
  rw [he] at hy'
  let y := L i x + a • v.val
  have hs := support s.profile.convex (hd hx') (hd hy') (hg _ hx')
  have hs' := support s.profile.convex (hd hy') (hd hx') (hg _ hy')
  rw [add_sub_cancel_left,real_inner_smul_right] at hs
  rw [← neg_sub,add_sub_cancel_left,inner_neg_right,real_inner_smul_right] at hs'
  have hb := hm.norm_sub_le hy' hx'
  rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ha.le] at hb
  have hb' := (real_inner_le_norm (G y - G (L i x)) v.val).trans
    (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  rw [inner_sub_left] at hb'
  have hh' : ⟪horizontal E G h L i x,v⟫ =
      (h i)⁻¹ * (a * ⟪G (L i x),v.val⟫) := by
    rw [horizontal,real_inner_smul_left,Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
    change a⁻¹ * _ = _
    rw [← ha']
    field_simp
  unfold potential
  rw [hh',he,← mul_add]
  refine ⟨mul_le_mul_of_nonneg_left hs (inv_pos.mpr hh).le,?_⟩
  rw [inv_mul_le_iff₀ hh,mul_add,mul_inv_cancel_left₀ hh.ne']
  change f y ≤ f (L i x) + a * ⟪G (L i x),v.val⟫ + h i * (((m:ℝ)+1) * ‖v.val‖^2)
  change f y + -(a*⟪G y,v.val⟫) ≤ f (L i x) at hs'
  rw [← ha']
  nlinarith only [hs',mul_le_mul_of_nonneg_left hb' ha.le,mul_nonneg (sq_nonneg a) (sq_nonneg ‖v.val‖)]

end Scale

variable {u : Ultrafilter ι}

theorem Scale.potential_limit (s : Scale (u : Filter ι) E D f G h L α C) :
    ∃ φ : X → ℝ, TendstoLocallyUniformlyOn (potential f h L) φ (u : Filter ι) (strip E α) := by
  have hb (x : X) (hx : x ∈ strip E α) :
      ∃ K : Set ℝ, IsCompact K ∧ ∀ᶠ i in (u : Filter ι), potential f h L i x ∈ K := by
    obtain ⟨a,_,ha⟩ := s.bounded_compact isCompact_singleton (singleton_subset_iff.mpr hx)
    exact ⟨Icc 0 a,isCompact_Icc,ha.mono fun _ hi => (hi x rfl).2⟩
  obtain ⟨φ,ht⟩ := ultra_limit hb
  exact ⟨φ,s.uniform_potential ht⟩

end Dar.Sections
