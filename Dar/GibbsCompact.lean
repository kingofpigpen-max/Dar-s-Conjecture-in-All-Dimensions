module

public import Dar.GibbsOperator
public import Dar.GibbsKernel
public import Dar.IntegralAscoli

@[expose] public section

/-!
# Compactness of the ambient averages on a normal patch

The section of evaluation may move with the body. Extend the form
by zero from that section to a common ball. In the resulting integral
only the kernel depends on the direction.
-/

open Set Metric MeasureTheory Module TauCeti Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace Dar.Gibbs
open Competitor Boundary

variable {n k : ℕ} [NeZero n] {V : E n → ℝ} {h : ℝ} {u : U n}
  {D : Set (E n)} {α : E n → Coform n k}

namespace Potential
variable (H : Potential V) (hh : 0 < h)
include H hh

private theorem unroll (u : U n) (t : ℝ)
    (hd : ∀ z ∈ closedBall (0:E n) (smallRadius n), radiusMap V h (t,z) u.val ∈ D) :
    (∫ z in closedBall 0 (smallRadius n), ζ n z • candidate V h α (t,z) u) =
      ∫ x in D, pullKernel V h k u t x (α x) := by
  let a := t • u.val
  let f := fun z => T V h z a
  let A := axis V h a
  let g := fun x => pullKernel V h k u t x (α x)
  let B := closedBall (0:E n) (smallRadius n)
  have hd' : ∀ z ∈ B, HasFDerivWithinAt f A B z := fun z _ =>
    (A.hasFDerivAt.const_add _).hasFDerivWithinAt
  have hf : Function.Injective f := fun _ _ he => (H.axis_inv hh a).injective
    (add_left_cancel he)
  have he (z : E n) : displace V h a (f z) = z := by
    unfold f T displace
    rw [add_sub_cancel_left,(H.axis_inv hh a).inverse_apply_eq.mpr rfl]
  have he' (x : E n) : f (displace V h a x) = x := by
    have hx := (H.axis_inv hh a).inverse_apply_eq.mp (show
      (axis V h a).inverse (x-center V h a) = displace V h a x from rfl)
    unfold f T
    rw [← hx,add_sub_cancel]
  have hz (x : E n) (hx : x ∉ f '' B) : g x = 0 := by
    have h₀ : ζ n (displace V h a x) = 0 :=
      not_ne_iff.mp fun hu => hx ⟨_,ζ_support n hu,he' x⟩
    unfold g pullKernel
    dsimp only
    rw [show t • u.val = a from rfl,h₀,mul_zero,_root_.smul_apply,zero_smul]
  have hsub : f '' B ⊆ D := image_subset_iff.mpr hd
  change _ = ∫ x in D, g x
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => hz x (mt (@hsub x) hx)),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_closedBall hd'
      hf.injOn g]
  apply integral_congr_ae
  apply ae_of_all
  intro z
  have hp : 0 < A.det := H.axis_det hh a
  change _ = |A.det| • g (f z)
  unfold g pullKernel
  dsimp only
  rw [show t • u.val = a from rfl,he,abs_of_pos hp]
  change ζ n z • candidate V h α (t,z) u = A.det •
    ((A.det⁻¹ * ζ n z) • candidate V h α (t,z) u)
  rw [smul_smul,mul_inv_cancel_left₀ hp.ne']

theorem candidate_continuousOn (ha : ContinuousOn α D)
    (hd : ∀ p ∈ Icc (1:ℝ) 2 ×ˢ closedBall (0:E n) (smallRadius n),
      radiusMap V h p u.val ∈ D) :
    ContinuousOn (fun p => candidate V h α p u)
      (Icc (1:ℝ) 2 ×ˢ closedBall 0 (smallRadius n)) := by
  have hv := (H.radiusMap_continuous hh).comp
    (f:=fun p : ℝ × E n => (p,u)) (continuous_id.prodMk continuous_const)
  have hd' := (H.radiusMap_fderiv hh).comp
    (f:=fun p : ℝ × E n => (p,u)) (continuous_id.prodMk continuous_const)
  have hq := ha.comp hv.continuousOn hd
  apply (alternatingFormEquiv (E n) k).symm.toLinearMap.continuous_of_finiteDimensional.comp_continuousOn
  intro p hp
  exact (ContinuousAlternatingMap.hasStrictFDerivAt_compContinuousLinearMap _).continuousAt.comp_continuousWithinAt
    ((hq.prodMk hd'.continuousOn) p hp)

theorem average_kernel (hD : IsCompact D) (ha : ContinuousOn α D)
    (hd : ∀ p ∈ Icc (1:ℝ) 2 ×ˢ closedBall (0:E n) (smallRadius n),
      radiusMap V h p u.val ∈ D) :
    average V h α u = ∫ p in Icc (1:ℝ) 2 ×ˢ D,
      pullKernel V h k u p.1 p.2 (α p.2) ∂(volume.prod volume) := by
  obtain ⟨c,hc,hl⟩ := H.growth
  have hP : Parameter (fun _ : Unit => V) c :=
    ⟨hc,fun _ => hl,fun _ => H.diff.continuous,fun _ => continuous_const⟩
  have hk := (hP.continuous_kernel (fun _ => H) hh k).comp
    (f:=fun p : ℝ × E n => ((),u,p)) (by fun_prop)
  have hi : ContinuousOn (fun p : ℝ × E n => pullKernel V h k u p.1 p.2 (α p.2))
      (Icc (1:ℝ) 2 ×ˢ D) :=
    hk.continuousOn.clm_apply (ha.comp continuous_snd.continuousOn fun _ hx => hx.2)
  rw [average,noise_integral (H.candidate_continuousOn hh ha hd),
    setIntegral_prod _ (hi.integrableOn_compact (isCompact_Icc.prod hD))]
  exact setIntegral_congr_fun measurableSet_Icc fun t ht =>
    H.unroll hh u t fun z hz => hd (t,z) ⟨ht,hz⟩

end Potential

variable {I : Type} [MetricSpace I] [CompactSpace I] {F : I → E n → ℝ} {c : ℝ}

set_option maxHeartbeats 900000 in
theorem Parameter.average_subsequence (P : Parameter F c) (H : ∀ i, Potential (F i))
    (hh : 0 < h) (p : ℕ → I) (D : ℕ → Set (E n)) (α : ℕ → E n → Coform n k)
    (hD : ∀ i, IsCompact (D i)) (ha : ∀ i, ContinuousOn (α i) (D i))
    {R B : ℝ} (hs : ∀ i, D i ⊆ closedBall 0 R) (hB : 0 < B)
    (hb : ∀ i, (∫ y in D i, ‖α i y‖) ≤ B)
    {J : Set (U n)}
    (hd : ∀ i, ∀ u ∈ J, ∀ z ∈ Icc (1:ℝ) 2 ×ˢ closedBall (0:E n) (smallRadius n),
      radiusMap (F (p i)) h z u.val ∈ D i) :
    ∃ (ψ : ℕ → ℕ) (v : C(U n,Blade n k)), StrictMono ψ ∧
      TendstoUniformlyOn (fun i => average (F (p (ψ i))) h (α (ψ i))) v atTop J := by
  let W := Icc (1:ℝ) 2 ×ˢ closedBall (0:E n) R
  let D' := fun i => Icc (1:ℝ) 2 ×ˢ D i
  let a := fun i => (D' i).indicator (fun z => α i z.2)
  have hm (i) : MeasurableSet (D' i) := measurableSet_Icc.prod (hD i).measurableSet
  have sub (i) : D' i ⊆ W := Set.prod_mono Subset.rfl (hs i)
  have hc (i) : IsCompact (D' i) := isCompact_Icc.prod (hD i)
  have hα (i) : ContinuousOn (fun z : ℝ × E n => α i z.2) (D' i) :=
    (ha i).comp continuous_snd.continuousOn fun _ hx => hx.2
  let μ : Measure (ℝ × E n) := volume.prod volume
  have hi (i) : IntegrableOn (a i) W μ :=
    (((hα i).integrableOn_compact (hc i)).integrable_indicator (hm i)).integrableOn
  have he (i) : (∫ z in W, ‖a i z‖ ∂μ) ≤ B := by
    have h₀ : (fun z => ‖a i z‖) = (D' i).indicator (fun z => ‖α i z.2‖) := by
      funext z
      by_cases hz : z ∈ D' i <;> simp [a,hz]
    rw [h₀,integral_indicator (hm i),Measure.restrict_restrict (hm i),
      inter_eq_left.mpr (sub i)]
    have heq := setIntegral_prod _ ((hα i).norm.integrableOn_compact (μ:=volume.prod volume) (hc i))
    refine le_trans (le_of_eq heq) ?_
    norm_num [setIntegral_const,Real.volume_real_Icc]
    exact hb i
  obtain ⟨ψ,v,hψ,ht⟩ := integral_subsequence (isCompact_Icc.prod (isCompact_closedBall _ _))
    (P.continuous_kernel H hh k) p a hB hi he
  refine ⟨ψ,v,hψ,?_⟩
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp ht ε hε] with i hi' u hu
  rw [(H _).average_kernel hh (hD _) (ha _) (hd _ u hu)]
  specialize hi' u
  have heq : (fun z : ℝ × E n =>
      pullKernel (F (p (ψ i))) h k u z.1 z.2 (a (ψ i) z)) =
      (D' (ψ i)).indicator (fun z =>
        pullKernel (F (p (ψ i))) h k u z.1 z.2 (α (ψ i) z.2)) := by
    funext z
    by_cases hz : z ∈ D' (ψ i) <;> simp [a,hz]
  rw [heq,integral_indicator (hm _),Measure.restrict_restrict (hm _),
    inter_eq_left.mpr (sub _)] at hi'
  exact hi'

end Dar.Gibbs
