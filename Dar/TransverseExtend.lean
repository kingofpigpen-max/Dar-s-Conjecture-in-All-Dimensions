module

public import Dar.Transverse
public import Mathlib.Analysis.InnerProductSpace.Rayleigh

@[expose] public section

/-!
# Joint convexity from a dense family of parameters

The third parameter in the convex combination absorbs errors from the
dense set. Local boundedness gives a cluster value of the form at every
point. Any choice of these values satisfies the joint inequality.
-/

open Set Filter Topology
open scoped RealInnerProductSpace

namespace Dar.Transverse
open Prekopa ContinuousLinearMap

variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {O S : Set X} {A : X → Operator F}

private theorem norm_control {U V : Operator F} (hp : U.IsPositive)
    (hb : ∀ v : F, ⟪U v,v⟫ ≤ 2 * ⟪V v,v⟫) : ‖U‖ ≤ 2 * ‖V‖ := by
  rw [U.norm_eq_iSup_rayleighQuotient hp.isSymmetric]
  refine ciSup_le fun v => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (V.rayleighQuotient_le_norm v)
    (show (0:ℝ) ≤ 2 by norm_num))
  simp only [rayleighQuotient,reApplyInnerSelf_apply,RCLike.re_to_real,abs_div,abs_sq,
    abs_of_nonneg (hp.inner_nonneg_left v)]
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right ((hb v).trans (by gcongr; exact le_abs_self _)) (sq_nonneg _)

private def Three (O S : Set X) (A : X → Operator F) : Prop :=
  ∀ z ∈ S, ∀ x ∈ S, ∀ y ∈ S, ∀ e ∈ O, ∀ p q r : ℝ, 0 < p → 0 < q → 0 < r →
    p+q+r=1 → p • x + q • y + r • e = z → ∀ v w,
    ⟪A z (p • v + q • w),p • v + q • w⟫ ≤ p*⟪A x v,v⟫ + q*⟪A y w,w⟫

private theorem local_control (hb : Three O S A) (hp : ∀ z ∈ S, (A z).IsPositive)
    {x z : X} (hx : x ∈ S) (hz : z ∈ S) (he : (2:ℝ) • z - x ∈ O) :
    ‖A z‖ ≤ 2 * ‖A x‖ := by
  apply norm_control (hp z hz)
  intro v
  have h := hb z hz x hx x hx _ he (1/4) (1/4) (1/2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by module) v v
  rw [← add_smul,show (1/4:ℝ) + 1/4 = 1/2 by norm_num,map_smul,real_inner_smul_left,
    real_inner_smul_right] at h
  linarith only [h]

variable [FiniteDimensional ℝ F]

private theorem choose_value (hO : IsOpen O) (hd : O ⊆ closure S)
    (hp : ∀ z ∈ S, (A z).IsPositive) (hb : Three O S A) (z : X) :
    ∃ T : Operator F, (z ∈ S → T = A z) ∧ (z ∈ O →
      ∃ f : ℕ → X, (∀ i, f i ∈ S) ∧ Tendsto f atTop (𝓝 z) ∧ Tendsto (A ∘ f) atTop (𝓝 T)) := by
  by_cases hs : z ∈ S
  · exact ⟨A z,fun _ => rfl,fun _ => ⟨fun _ => z,fun _ => hs,tendsto_const_nhds,tendsto_const_nhds⟩⟩
  by_cases hz : z ∈ O
  · obtain ⟨f,hf,hz'⟩ := mem_closure_iff_seq_limit.mp (hd hz)
    have h₁ : Tendsto (fun i => (2:ℝ) • z - f i) atTop (𝓝 ((2:ℝ) • z-z)) :=
      tendsto_const_nhds.sub hz'
    obtain ⟨k,hk⟩ := (h₁.eventually (hO.eventually_mem (by simpa [two_smul] using hz))).exists
    have h₂ : Tendsto (fun i => (2:ℝ) • f i - f k) atTop (𝓝 ((2:ℝ) • z - f k)) :=
      (hz'.const_smul _).sub tendsto_const_nhds
    have h₃ : ∀ᶠ i in atTop, (A ∘ f) i ∈ Metric.closedBall (0 : Operator F) (2*‖A (f k)‖) := by
      filter_upwards [h₂.eventually (hO.eventually_mem hk)] with i hi
      rw [Metric.mem_closedBall,dist_zero_right]
      exact local_control hb hp (hf k) (hf i) hi
    obtain ⟨T,_,φ,hφ,hT⟩ := (isCompact_closedBall _ _).tendsto_subseq' h₃.frequently
    exact ⟨T,fun h => (hs h).elim,fun _ => ⟨f ∘ φ,fun i => hf _,hz'.comp hφ.tendsto_atTop,hT⟩⟩
  exact ⟨0,fun h => (hs h).elim,fun h => (hz h).elim⟩

omit [FiniteDimensional ℝ F] [NormedAddCommGroup X] [NormedSpace ℝ X] in
private theorem eval_limit {f : ℕ → X} {T : Operator F} (ht : Tendsto (A ∘ f) atTop (𝓝 T))
    (v w : F) : Tendsto (fun i => ⟪A (f i) v,w⟫) atTop (𝓝 ⟪T v,w⟫) :=
  ((show Continuous (fun U : Operator F => ⟪U v,w⟫) by fun_prop).tendsto T).comp ht

omit [FiniteDimensional ℝ F] in
private theorem pass_to_limit {B : X → Operator F} (hO : IsOpen O)
    (hp : ∀ z ∈ S, (A z).IsPositive) (hb : Three O S A)
    (ha : ∀ z ∈ O, ∃ f : ℕ → X, (∀ i, f i ∈ S) ∧ Tendsto f atTop (𝓝 z) ∧
      Tendsto (A ∘ f) atTop (𝓝 (B z))) :
    (∀ z ∈ O, (B z).IsPositive) ∧ Three O O B := by
  constructor
  · intro z hz
    obtain ⟨f,hf,_,ht⟩ := ha z hz
    apply (isPositive_iff _).mpr
    constructor
    · intro v w
      change ⟪B z v,w⟫ = ⟪v,B z w⟫
      rw [real_inner_comm (B z w) v]
      apply tendsto_nhds_unique (eval_limit ht v w)
      apply (eval_limit ht w v).congr'
      filter_upwards with i
      rw [(hp _ (hf i)).inner_left_eq_inner_right,real_inner_comm]
    · intro v
      exact ge_of_tendsto (eval_limit ht v v) (Eventually.of_forall fun i =>
        (hp _ (hf i)).inner_nonneg_left v)
  intro z hz x hx y hy e he p q r hp' hq hr hsum hxyz v w
  obtain ⟨f,hf,hf',ht⟩ := ha z hz
  obtain ⟨g,hg,hg',hu⟩ := ha x hx
  obtain ⟨l,hl,hl',hv⟩ := ha y hy
  let a (i : ℕ) := r⁻¹ • (f i - (p • g i + q • l i))
  have he' : Tendsto a atTop (𝓝 e) := by
    have hh := (hf'.sub ((hg'.const_smul p).add (hl'.const_smul q))).const_smul r⁻¹
    rwa [← hxyz,add_sub_cancel_left,inv_smul_smul₀ hr.ne'] at hh
  apply le_of_tendsto_of_tendsto (eval_limit ht _ _)
    (((eval_limit hu v v).const_mul p).add ((eval_limit hv w w).const_mul q))
  filter_upwards [he'.eventually (hO.eventually_mem he)] with i hi
  apply hb _ (hf i) _ (hg i) _ (hl i) _ hi p q r hp' hq hr hsum _ v w
  unfold a
  rw [smul_inv_smul₀ hr.ne',add_sub_cancel]

omit [FiniteDimensional ℝ F] in
private theorem joint_of_three (hO : IsOpen O) (hc : Convex ℝ O)
    (hp : ∀ z ∈ O, (A z).IsPositive) (hb : Three O O A) : Joint O A := by
  refine ⟨hc,hO,hp,?_⟩
  intro x hx y hy v w t ht
  rcases ht.1.eq_or_lt with ht₀|ht₀
  · simp [← ht₀]
  rcases ht.2.eq_or_lt with ht₁|ht₁
  · simp [ht₁]
  let z := (1-t) • x + t • y
  have hz : z ∈ O := hc hx hy (sub_nonneg.mpr ht₁.le) ht₀.le (by ring)
  let p (r : ℝ) := (1-r)*(1-t)
  let q (r : ℝ) := (1-r)*t
  let F₁ (r : ℝ) := ⟪A z (p r • v + q r • w),p r • v + q r • w⟫
  let F₂ (r : ℝ) := p r * ⟪A x v,v⟫ + q r * ⟪A y w,w⟫
  have h₁ : Continuous F₁ := by unfold F₁ p q; fun_prop
  have h₂ : Continuous F₂ := by unfold F₂ p q; fun_prop
  have h : F₁ 0 ≤ F₂ 0 := by
    apply le_of_tendsto_of_tendsto (h₁.continuousWithinAt (s := Ioi 0) (x := 0))
      (h₂.continuousWithinAt (s := Ioi 0) (x := 0))
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)] with r hr hr'
    have hr' : r < 1 := hr'
    apply hb _ hz _ hx _ hy _ hz (p r) (q r) r
      (mul_pos (sub_pos.mpr hr') (sub_pos.mpr ht₁)) (mul_pos (sub_pos.mpr hr') ht₀) hr _ _ v w
    · unfold p q; ring
    · unfold p q z; module
  simpa [F₁,F₂,p,q,z] using h

theorem extend_joint (hO : IsOpen O) (hc : Convex ℝ O) (_hs : S ⊆ O) (hd : O ⊆ closure S)
    (hp : ∀ z ∈ S, (A z).IsPositive)
    (hb : ∀ z ∈ S, ∀ x ∈ S, ∀ y ∈ S, ∀ e ∈ O, ∀ p q r : ℝ, 0 < p → 0 < q → 0 < r →
      p+q+r=1 → p • x + q • y + r • e = z → ∀ v w,
      ⟪A z (p • v + q • w),p • v + q • w⟫ ≤ p*⟪A x v,v⟫ + q*⟪A y w,w⟫) :
    ∃ B : X → Operator F, Joint O B ∧ EqOn B A S := by
  choose B he hb' using choose_value hO hd hp hb
  obtain ⟨hp',hthree⟩ := pass_to_limit hO hp hb hb'
  exact ⟨B,joint_of_three hO hc hp' hthree,fun z hz => he z hz⟩

end Dar.Transverse
