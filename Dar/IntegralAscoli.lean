module

public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.ContinuousMap.Compact

@[expose] public section

/-!
# Compactness for continuous kernels acting on a bounded family in L¹

The domain of integration and the kernel parameters range over compact
sets. The input functions need not be bounded pointwise or converge.
-/

open Set Metric Filter Topology MeasureTheory

namespace Dar.Gibbs

variable {I U Z V W : Type}
  [MetricSpace I] [CompactSpace I] [MetricSpace U] [CompactSpace U]
  [MetricSpace Z] [SecondCountableTopology Z] [MeasurableSpace Z] [BorelSpace Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W]

private theorem take_subsequence {f : ℕ → U → W} {C : ℝ}
    (hb : ∀ i u, ‖f i u‖ ≤ C)
    (he : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ u v : U, dist u v < δ → ∀ i, dist (f i u) (f i v) < ε) :
    ∃ (ψ : ℕ → ℕ) (v : C(U,W)), StrictMono ψ ∧ TendstoUniformly (f ∘ ψ) v atTop := by
  let F : ℕ → C(U,W) := fun i => ⟨f i,by
    apply Metric.continuous_iff.mpr
    intro u ε hε
    obtain ⟨δ,hδ,hd⟩ := he ε hε
    exact ⟨δ,hδ,fun v hv => hd v u hv i⟩⟩
  have hE : Equicontinuous ((ContinuousMap.toFun : C(U,W) → U → W) ∘
      (Subtype.val : range F → C(U,W))) := by
    intro u
    apply Metric.equicontinuousAt_iff.mpr
    intro ε hε
    obtain ⟨δ,hδ,hd⟩ := he ε hε
    refine ⟨δ,hδ,?_⟩
    rintro v hv ⟨_,i,rfl⟩
    exact hd u v (by rwa [dist_comm]) i
  have : T2Space (UniformOnFun U W {K | IsCompact K}) :=
    UniformOnFun.t2Space_of_covering (eq_univ_iff_forall.mpr fun x =>
      mem_sUnion_of_mem (mem_singleton x) isCompact_singleton)
  have hc : IsCompact (closure (range F)) := by
    apply ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
      (F:=ContinuousMap.toFun) (𝔖:={K : Set U | IsCompact K}) (fun _ h => h)
      ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding
      (fun K _ => hE.equicontinuousOn K)
    intro K _ u _
    refine ⟨closedBall (0:W) C,isCompact_closedBall _ _,?_⟩
    rintro _ ⟨i,rfl⟩
    exact mem_closedBall_zero_iff.mpr (hb i u)
  obtain ⟨v,-,ψ,hψ,ht⟩ := hc.tendsto_subseq (fun i => subset_closure (mem_range_self (f:=F) i))
  exact ⟨ψ,v,hψ,ContinuousMap.tendsto_iff_tendstoUniformly.mp ht⟩

set_option maxHeartbeats 600000 in
theorem integral_subsequence {μ : Measure Z} {D : Set Z} (hD : IsCompact D)
    {K : I × U × Z → V →L[ℝ] W} (hK : Continuous K) (p : ℕ → I) (a : ℕ → Z → V)
    {B : ℝ} (hB : 0 < B) (ha : ∀ i, IntegrableOn (a i) D μ)
    (hb : ∀ i, (∫ z in D, ‖a i z‖ ∂μ) ≤ B) :
    ∃ (ψ : ℕ → ℕ) (v : C(U,W)), StrictMono ψ ∧
      TendstoUniformly (fun i u => ∫ z in D, K (p (ψ i),u,z) (a (ψ i) z) ∂μ) v atTop := by
  let S : Set (I × U × Z) := univ ×ˢ univ ×ˢ D
  have hS : IsCompact S := isCompact_univ.prod (isCompact_univ.prod hD)
  obtain ⟨M,hM⟩ := hS.exists_bound_of_continuousOn hK.continuousOn
  let C := max 0 M
  have he (i : ℕ) (u : U) : ∀ᵐ z ∂μ.restrict D, ‖K (p i,u,z) (a i z)‖ ≤ C*‖a i z‖ := by
    filter_upwards [ae_restrict_mem hD.measurableSet] with z hz
    exact ((K _).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      ((hM _ ⟨mem_univ _,mem_univ _,hz⟩).trans (le_max_right _ _)) (norm_nonneg _))
  have hi (i : ℕ) (u : U) : IntegrableOn (fun z => K (p i,u,z) (a i z)) D μ := by
    have h : Continuous (fun z => K (p i,u,z)) := by fun_prop
    have hev : Continuous (fun p : (V →L[ℝ] W) × V => p.1 p.2) :=
      continuous_fst.clm_apply continuous_snd
    exact ((ha i).norm.const_mul C).mono'
      (hev.comp_aestronglyMeasurable (h.aestronglyMeasurable.prodMk
        (ha i).aestronglyMeasurable)) (he i u)
  apply take_subsequence (f:=fun i u => ∫ z in D, K (p i,u,z) (a i z) ∂μ) (C:=C*B)
  · intro i u
    refine (norm_integral_le_of_norm_le ((ha i).norm.const_mul C) (he i u)).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hb i) (le_max_left _ _)
  intro ε hε
  let d := ε/(2*B)
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.mp
    (hS.uniformContinuousOn_of_continuous hK.continuousOn) d hd
  refine ⟨δ,hδ,fun u v huv i => ?_⟩
  rw [dist_eq_norm,← integral_sub (hi i u) (hi i v)]
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le ((ha i).norm.const_mul d) ?_) ?_
  · filter_upwards [ae_restrict_mem hD.measurableSet] with z hz
    have hm : (p i,u,z) ∈ S := ⟨mem_univ _,mem_univ _,hz⟩
    have hm' : (p i,v,z) ∈ S := ⟨mem_univ _,mem_univ _,hz⟩
    have hl := h _ hm _ hm' (by simpa [Prod.dist_eq,max_lt_iff,hδ] using huv)
    rw [dist_eq_norm] at hl
    exact ((K (p i,u,z)-K (p i,v,z)).le_opNorm (a i z)).trans
      (mul_le_mul_of_nonneg_right hl.le (norm_nonneg _))
  · rw [integral_const_mul]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hb i) hd.le) ?_
    unfold d
    field_simp
    linarith

end Dar.Gibbs
