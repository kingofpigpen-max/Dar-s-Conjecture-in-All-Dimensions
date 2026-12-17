module

public import Dar.GibbsDeriv
public import Dar.GibbsSection

@[expose] public section

/-!
# Continuous dependence of the Gibbs coordinates

Fix the noise scale. A common quadratic lower bound gives local
domination for every tilted moment, including its derivative in the
tilt. Consequently both the center and the covariance frame vary
continuously together with their first derivatives.
-/

open Module Set Filter Topology Metric MeasureTheory InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace Dar.Gibbs
open Competitor

variable {n : ℕ} {I : Type} [TopologicalSpace I]
  {G H : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

structure Varying (f : I → E n → G) : Prop where
  diff : ∀ i, Differentiable ℝ (f i)
  value : Continuous (fun p : I × E n => f p.1 p.2)
  deriv : Continuous (fun p : I × E n => fderiv ℝ (f p.1) p.2)

namespace Varying
variable {f : I → E n → G} {g : I → E n → H}

theorem pair (hf : Varying f) (hg : Varying g) :
    Varying (fun i u => (f i u,g i u)) := by
  refine ⟨fun i => (hf.diff i).prodMk (hg.diff i),hf.value.prodMk hg.value,?_⟩
  apply continuous_clm_apply.mpr
  intro v
  apply ((hf.deriv.clm_apply (continuous_const (y:=v))).prodMk
    (hg.deriv.clm_apply (continuous_const (y:=v)))).congr
  intro p
  rw [(((hf.diff p.1 p.2).hasFDerivAt).prodMk (hg.diff p.1 p.2).hasFDerivAt).fderiv]
  rfl

theorem local_comp (hf : Varying f)
    (hl : ∀ p : I × E n, ∃ L : G → H, ContDiffAt ℝ 1 L (f p.1 p.2) ∧
      ∀ᶠ z : I × E n in 𝓝 p, L (f z.1 z.2) = g z.1 z.2) : Varying g := by
  have he {L : G → H} {p : I × E n}
      (e : ∀ᶠ z : I × E n in 𝓝 p, L (f z.1 z.2) = g z.1 z.2) :
      L ∘ f p.1 =ᶠ[𝓝 p.2] g p.1 := by
    have hc : Continuous (fun u : E n => (p.1,u)) := continuous_const.prodMk continuous_id
    exact (hc.tendsto p.2).eventually e
  refine ⟨?_,continuous_iff_continuousAt.mpr ?_,continuous_iff_continuousAt.mpr ?_⟩
  · intro i u
    obtain ⟨L,hL,e⟩ := hl (i,u)
    exact ((hL.differentiableAt one_ne_zero).comp u (hf.diff i u)).congr_of_eventuallyEq (he e).symm
  · intro p
    obtain ⟨L,hL,e⟩ := hl p
    exact (hL.continuousAt.comp (f := fun z : I × E n => f z.1 z.2) hf.value.continuousAt).congr e
  · intro p
    obtain ⟨L,hL,e⟩ := hl p
    apply (((hL.continuousAt_fderiv one_ne_zero).comp
      (f:=fun z : I × E n => f z.1 z.2) hf.value.continuousAt).clm_comp hf.deriv.continuousAt).congr
    filter_upwards [eventually_eventually_nhds.mpr e,
      (hf.value.tendsto p).eventually (hL.eventually (by simp))] with z he' hc
    rw [← (he he').fderiv_eq, fderiv_comp _ (hc.differentiableAt one_ne_zero) (hf.diff z.1 z.2)]
    rfl

theorem comp (hf : Varying f) {L : G → H} (hl : ∀ i u, ContDiffAt ℝ 1 L (f i u)) :
    Varying (fun i u => L (f i u)) :=
  hf.local_comp fun p => ⟨L,hl p.1 p.2,Eventually.of_forall fun _ => rfl⟩

theorem axis_of_covariance {M : I → E n → E n →L[ℝ] E n}
    (hm : Varying M) (hp : ∀ i u, (M i u).IsPositive) (hi : ∀ i u, (M i u).IsInvertible) :
    Varying (fun i u => root (M i u)) := by
  apply hm.local_comp
  intro p
  obtain ⟨f,hf,he⟩ := exists_smooth_root_at (hp p.1 p.2) (hi p.1 p.2)
  refine ⟨f,hf.of_le (by simp),?_⟩
  filter_upwards [(hm.value.tendsto p).eventually he] with z hz
  exact hz (hp _ _)

end Varying

structure Parameter (F : I → E n → ℝ) (c : ℝ) : Prop where
  positive : 0 < c
  lower : ∀ i x, c * ‖x‖^2 ≤ F i x
  cont : ∀ i, Continuous (F i)
  vary : ∀ x, Continuous (fun i => F i x)

namespace Parameter

variable [FirstCountableTopology I] [NeZero n] {F : I → E n → ℝ} {c h : ℝ}
  (P : Parameter F c) (hh : 0 < h) {f : E n → G}

include P hh

theorem continuous_moment (hf : Growth f) :
    Continuous (fun z : I × E n => moment (F z.1) h f z.2) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  let B := fun x : E n => c * ‖x‖^2
  obtain ⟨b,hb,hb'⟩ := growth_bound (F:=B) hh P.positive (fun _ => le_rfl) hf (‖z.2‖+1)
  unfold moment
  apply continuousAt_of_dominated _ _ hb
  · apply ae_of_all
    intro x
    have hc := (P.vary x).comp (continuous_fst (Y:=E n))
    unfold mass
    exact ((((continuous_snd.inner continuous_const).sub hc).div_const h).rexp.smul
      continuous_const).continuousAt
  · exact Eventually.of_forall fun z =>
      ((mass_cont (P.cont z.1) h z.2).smul hf.1).aestronglyMeasurable
  · filter_upwards [((continuous_snd (X:=I) (Y:=E n)).norm.tendsto z).eventually
      (gt_mem_nhds (lt_add_one ‖z.2‖))] with p hp
    apply ae_of_all
    intro x
    refine le_trans ?_ (hb' p.2 hp.le x)
    rw [norm_smul,norm_smul,Real.norm_of_nonneg (mass_pos _ _ _ _).le,
      Real.norm_of_nonneg (mass_pos _ _ _ _).le]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (sub_le_sub_left (P.lower p.1 x) _) hh.le)) (norm_nonneg _)

theorem varying_moment (hf : Growth f) :
    Varying (fun i => moment (F i) h f) := by
  have he := fun i => moment_deriv (P.cont i) hh P.positive (P.lower i) hf
  exact ⟨fun i u => (he i u).differentiableAt,P.continuous_moment hh hf,
    (P.continuous_moment hh (hf.insert h)).congr fun z => (he z.1 z.2).fderiv.symm⟩

theorem varying_avg (hf : Growth f) :
    Varying (fun i => avg (F i) h f) := by
  have hpair := (P.varying_moment hh (Growth.const (1:ℝ))).pair (P.varying_moment hh hf)
  let L := fun z : ℝ × G => z.1⁻¹ • z.2
  have ht := hpair.comp (L:=L) (fun i u => by
    have ha := mass_integral_pos (P.cont i) hh P.positive (P.lower i) u
    refine (contDiffAt_fst.inv ?_).smul contDiffAt_snd
    simpa only [moment,smul_eq_mul,mul_one] using ha.ne')
  convert ht using 1
  funext i u
  simp only [L,avg_eq,moment,smul_eq_mul,mul_one]

theorem varying_center : Varying (fun i => center (F i) h) :=
  P.varying_avg hh (Growth.id n)

theorem varying_covariance : Varying (fun i => covariance (F i) h) := by
  let R : E n →L[ℝ] E n →L[ℝ] E n →L[ℝ] E n := rankOne ℝ
  let L := fun p : (E n →L[ℝ] E n) × E n => p.1 - R p.2 p.2
  have hpair := (P.varying_avg hh ((Growth.sub_const (0:E n)).rank
    (Growth.sub_const (0:E n)))).pair (P.varying_center hh)
  have ht := hpair.comp (L:=L) (fun _ _ => by unfold L; fun_prop)
  convert ht using 1
  funext i u
  unfold L R
  rw [shifted_covariance (P.cont i) hh P.positive (P.lower i) 0 u,sub_zero,
    add_sub_cancel_right]

theorem varying_axis : Varying (fun i => axis (F i) h) :=
  (P.varying_covariance hh).axis_of_covariance
    (fun i => covariance_pos (P.cont i) hh P.positive (P.lower i))
    (fun i => covariance_invertible (P.cont i) hh P.positive (P.lower i))

end Parameter
end Dar.Gibbs
