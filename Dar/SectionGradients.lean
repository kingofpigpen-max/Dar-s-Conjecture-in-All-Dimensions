module

public import Dar.SectionPotentials

@[expose] public section

/-!
# Uniform convergence of horizontal gradients

The error of a horizontal difference quotient is bounded uniformly by
its step size times a fixed constant. Comparing these quotients in the
direction of the gradient difference gives convergence in norm.
-/

open Set Filter Topology MeasureTheory Metric
open scoped RealInnerProductSpace Pointwise NNReal

namespace Dar.Sections

variable {X ι : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] {D : Set X} {f : X → ℝ} {G : X → X} {E : Submodule ℝ X}
  {l : Filter ι} {h : ι → ℝ} {L : ι → X ≃L[ℝ] X} {α C : ℝ}

omit [FiniteDimensional ℝ X] in
private theorem direction (g : X) {t : ℝ} (ht : 0 < t) (hg : g ≠ 0) :
    ∃ v : X, ‖v‖ = t ∧ ⟪g,v⟫ = t*‖g‖ := by
  have h := norm_pos_iff.mpr hg
  refine ⟨(t/‖g‖) • g,?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (by positivity),div_mul_cancel₀ _ h.ne']
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq]
  field_simp

theorem enlarge {K : Set X} (hk : IsCompact K) (ho : K ⊆ strip E α) :
    ∃ B : Set X, IsCompact B ∧ B ⊆ strip E α ∧ K ⊆ B ∧
      ∀ x ∈ K, ∀ v : E, ‖v‖ ≤ 1 → x+v.val ∈ B := by
  let S := (E : Set X) ∩ closedBall (0:X) 1
  have hs : IsCompact S := (isCompact_closedBall _ _).inter_left E.isClosed_of_finiteDimensional
  refine ⟨K+S,hk.add hs,?_,?_,?_⟩
  · rintro _ ⟨x,hx,y,hy,rfl⟩
    exact mem_strip_add (ho hx) ⟨y,hy.1⟩
  · intro x hx
    exact ⟨x,hx,0,⟨E.zero_mem,mem_closedBall_self zero_le_one⟩,add_zero x⟩
  intro x hx v hv
  exact ⟨x,hx,v.val,⟨v.property,by rw [mem_closedBall,dist_zero_right]; exact hv⟩,rfl⟩

structure Limit (s : Scale l E D f G h L α C) (φ : X → ℝ) (g : X → E) : Prop where
  fn : TendstoLocallyUniformlyOn (potential f h L) φ l (strip E α)
  grad : TendstoLocallyUniformlyOn (horizontal E G h L) g l (strip E α)

namespace Scale

variable (s : Scale l E D f G h L α C)
include s

theorem horizontal_bounded {K : Set X} (hk : IsCompact K) (ho : K ⊆ strip E α) :
    ∃ a : ℝ, 1 ≤ a ∧ ∀ᶠ i in l, ∀ z ∈ K, ‖horizontal E G h L i z‖ ≤ a := by
  obtain ⟨B,hb,hbo,hk',hv⟩ := enlarge hk ho
  obtain ⟨a,ha,ht⟩ := s.bounded_compact hb hbo
  obtain ⟨M,_,hm⟩ := s.horizontal_test
  refine ⟨a,ha,?_⟩
  filter_upwards [ht,hm B hb] with i hi hi' x hx
  by_cases he : horizontal E G h L i x = 0
  · rw [he,norm_zero]; exact zero_le_one.trans ha
  obtain ⟨v,hn,he⟩ := direction _ one_pos he
  have hy := hv x hx v hn.le
  have he' := (hi' x (hk' hx) v hy).1
  rw [he,one_mul] at he'
  exact (le_add_of_nonneg_left (hi x (hk' hx)).2.1).trans (he'.trans (hi _ hy).2.2)

theorem uniform_horizontal [l.NeBot] {φ : X → ℝ} {g : X → E}
    (hf : TendstoLocallyUniformlyOn (potential f h L) φ l (strip E α))
    (hg : ∀ x ∈ strip E α, Tendsto (fun i => horizontal E G h L i x) l (𝓝 (g x))) :
    TendstoLocallyUniformlyOn (horizontal E G h L) g l (strip E α) := by
  obtain ⟨M,hM,hm⟩ := s.horizontal_test
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact (open_strip E α)).mpr
  intro K ho hk
  obtain ⟨B,hb,hbo,hk',hv⟩ := enlarge hk ho
  have ht := (tendstoLocallyUniformlyOn_iff_forall_isCompact (open_strip E α)).mp hf B hbo hb
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  let t := min 1 (ε / (2*M))
  have ht₀ : 0 < t := by unfold t; positivity
  have ht₁ : M * t^2 ≤ ε*t/2 := by
    have he := (le_div_iff₀ (show 0 < 2*M by positivity)).mp (show t ≤ ε/(2*M) from min_le_right _ _)
    linarith only [mul_le_mul_of_nonneg_right he ht₀.le]
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht (ε*t/4) (by positivity),hm B hb] with i hi hm' x hx
  rw [dist_eq_norm]
  by_cases he : g x - horizontal E G h L i x = 0
  · rwa [he,norm_zero]
  obtain ⟨v,hn,he⟩ := direction _ ht₀ he
  have hy := hv x hx v (hn.le.trans (min_le_left _ _))
  have h₁ : φ x + ⟪g x,v⟫ ≤ φ (x+v.val) := by
    apply le_of_tendsto_of_tendsto ((hf.tendsto_at (ho hx)).add ((hg x (ho hx)).inner tendsto_const_nhds))
      (hf.tendsto_at (hbo hy))
    exact (hm B hb).mono fun _ ha => (ha _ (hk' hx) v hy).1
  have h₂ := (hm' _ (hk' hx) v hy).2
  have h₃ := hi _ hy
  have h₄ := hi x (hk' hx)
  rw [Real.dist_eq,abs_lt] at h₃ h₄
  rw [hn] at h₂
  rw [inner_sub_left] at he
  apply lt_of_mul_lt_mul_left _ ht₀.le
  linarith only [ht₁,h₁,h₂,h₃.2,h₄.1,he]

end Scale

theorem Scale.limit {u : Ultrafilter ι} (s : Scale (u : Filter ι) E D f G h L α C) :
    ∃ φ : X → ℝ, ∃ g : X → E, Limit s φ g := by
  obtain ⟨φ,hφ⟩ := s.potential_limit
  have hb (x : X) (hx : x ∈ strip E α) :
      ∃ K : Set E, IsCompact K ∧ ∀ᶠ i in (u : Filter ι), horizontal E G h L i x ∈ K := by
    obtain ⟨a,_,ha⟩ := s.horizontal_bounded isCompact_singleton (singleton_subset_iff.mpr hx)
    refine ⟨closedBall 0 a,isCompact_closedBall _ _,?_⟩
    filter_upwards [ha] with i hi
    rw [mem_closedBall,dist_zero_right]
    exact hi x rfl
  obtain ⟨g,hg⟩ := ultra_limit hb
  exact ⟨φ,g,hφ,s.uniform_horizontal hφ hg⟩

namespace Limit
variable [l.NeBot] {s : Scale l E D f G h L α C} {φ : X → ℝ} {g : X → E} (t : Limit s φ g)
include t

theorem support {x : X} (hx : x ∈ strip E α) (v : E) : φ x + ⟪g x,v⟫ ≤ φ (x+v.val) := by
  obtain ⟨M,_,hm⟩ := s.horizontal_test
  apply le_of_tendsto_of_tendsto ((t.fn.tendsto_at hx).add ((t.grad.tendsto_at hx).inner tendsto_const_nhds))
    (t.fn.tendsto_at (mem_strip_add hx v))
  filter_upwards [hm {x,x+v.val} (by simp)] with i hi
  exact (hi x (by simp) v (by simp)).1

theorem midpoint {x y : X} (hx : x ∈ strip E α) (hy : y ∈ strip E α) :
    φ (midpoint ℝ x y) ≤ (φ x+φ y)/2 := by
  have hz := (convex_strip E α).midpoint_mem hx hy
  apply le_of_tendsto_of_tendsto (t.fn.tendsto_at hz)
    (((t.fn.tendsto_at hx).add (t.fn.tendsto_at hy)).div_const 2)
  obtain ⟨_,_,hh⟩ := s.bounded_compact (K := {x,y}) (by simp) (insert_subset hx (singleton_subset_iff.mpr hy))
  filter_upwards [hh,s.pos] with i hi hh'
  have hf := (s.profile.convex.2) (hi x (by simp)).1 (hi y (by simp)).1
    (a := 1/2) (b := 1/2) (by norm_num) (by norm_num) (by norm_num)
  simp only [potential,midpoint_eq_smul_add,invOf_eq_inv,map_smul,map_add,smul_add,one_div,smul_eq_mul] at hf ⊢
  linarith only [mul_le_mul_of_nonneg_left hf (inv_pos.mpr hh').le]

theorem grad_zero : g 0 = 0 := by
  have hx : (0:X) ∈ strip E α := by
    have hα := s.inner
    simp [strip,hα]
  apply tendsto_nhds_unique (t.grad.tendsto_at hx)
  simp [horizontal,s.profile.stationary]

end Limit
end Dar.Sections
