module

public import Dar.GibbsHomotopy
public import Dar.PathSamples

@[expose] public section

/-!
# Data for the weak homotopy formula

The value and derivative of the endpoint map are recorded at the
base point. The value and derivative of the second map are taken
at the moving point. Both integrands are continuous functions of
these data wherever the differential form is continuous.
-/

open Set MeasureTheory Filter Topology Metric
open scoped ContDiff NNReal

namespace Dar.Gibbs.Path
open Competitor

noncomputable section

variable {n k : ℕ} {Γ Q : E n → E n} {J U : Set (E n)}
  {γ q : ℕ → E n → E n} {K M : ℝ≥0}

abbrev Data (n : ℕ) := (ℝ × E n) × (E n × (E n →L[ℝ] E n)) × E n × (E n →L[ℝ] E n)
abbrev Field (n k : ℕ) := E n → E n [⋀^Fin (k+1)]→L[ℝ] ℝ

def sample (Γ Q : E n → E n) (p : ℝ × E n) : Data n :=
  let x := linearPath Q p.1 p.2
  (p,(Q p.2,fderiv ℝ Q p.2),Γ x,fderiv ℝ Γ x)

theorem path_continuous (hq : Continuous Q) :
    Continuous (fun p : ℝ × E n => linearPath Q p.1 p.2) := by
  unfold linearPath
  fun_prop

theorem sample_measurable (hΓ : Continuous Γ) (hQ : Continuous Q) :
    Measurable (sample Γ Q) :=
  measurable_id.prodMk (((hQ.measurable.comp measurable_snd).prodMk
    ((measurable_fderiv ℝ Q).comp measurable_snd)).prodMk
    ((hΓ.measurable.prodMk (measurable_fderiv ℝ Γ)).comp (path_continuous hQ).measurable))

def ends (β : Field n k) (φ : E n → ℝ) (e : Fin (k+1) → E n) (p : Data n × Data n) :=
  φ p.1.1.2 * (β p.2.2.2.1 (p.2.2.2.2 ∘ p.2.2.1.2 ∘ e) - β p.1.2.2.1 (p.1.2.2.2 ∘ e))

def velocity (p : Data n) (x : E n) :=
  (1-p.1.1) • x + p.1.1 • p.2.1.2 x

def frame (e : Fin (k+1) → E n) (i : Fin (k+1)) (p : Data n) : Fin (k+1) → E n :=
  Fin.cons (p.2.1.1-p.1.2) (velocity p ∘ e ∘ i.succAbove)

def flux (β : Field n k) (φ : E n → ℝ) (e : Fin (k+1) → E n) (p : Data n) :=
  ∑ i : Fin (k+1), (-1:ℝ)^i.val * fderiv ℝ φ p.1.2 (e i) *
    β p.2.2.1 (p.2.2.2 ∘ frame e i p)

variable {L : Set (Data n)} {β : Field n k} {φ : E n → ℝ}

theorem ends_continuous (hβ : ContinuousOn β U) (hφ : Continuous φ)
    (e : Fin (k+1) → E n) (hL : ∀ p ∈ L, p.2.2.1 ∈ U) :
    ContinuousOn (ends β φ e) (L ×ˢ L) := by
  have he : Continuous (fun p : Data n × Data n => p.2.2.2.2 ∘ p.2.2.1.2 ∘ e) :=
    continuous_pi fun i => by simp only [Function.comp_apply]; fun_prop
  have he' : Continuous (fun p : Data n × Data n => p.1.2.2.2 ∘ e) :=
    continuous_pi fun i => by simp only [Function.comp_apply]; fun_prop
  exact (hφ.comp continuous_fst.fst.snd).continuousOn.mul
    (((hβ.comp continuous_snd.snd.snd.fst.continuousOn (fun p (hp : p ∈ L ×ˢ L) => hL p.2 hp.2)).eval
      he.continuousOn).sub ((hβ.comp continuous_fst.snd.snd.fst.continuousOn
        (fun p (hp : p ∈ L ×ˢ L) => hL p.1 hp.1)).eval he'.continuousOn))

theorem frame_continuous (e : Fin (k+1) → E n) (i : Fin (k+1)) :
    Continuous (frame e i) := by
  apply Continuous.finCons
  · fun_prop
  · apply continuous_pi
    intro j
    simp only [Function.comp_apply,velocity]
    fun_prop

theorem flux_continuous (hβ : ContinuousOn β U) (hφ : ContDiff ℝ ∞ φ)
    (e : Fin (k+1) → E n) (hL : ∀ p ∈ L, p.2.2.1 ∈ U) :
    ContinuousOn (flux β φ e) L := by
  have hc := hφ.continuous_fderiv (by simp)
  refine continuousOn_finsetSum _ fun i _ => ?_
  have h : Continuous (fun p : Data n => p.2.2.2 ∘ frame e i p) :=
    continuous_pi fun j => continuous_snd.snd.snd.clm_apply
      ((continuous_apply j).comp (frame_continuous e i))
  exact (continuous_const.mul ((hc.comp continuous_fst.snd).clm_apply
    continuous_const)).continuousOn.mul
      ((hβ.comp continuous_snd.snd.fst.continuousOn (fun p hp => hL p hp)).eval h.continuousOn)

theorem ends_sample (Γ Q : E n → E n) (β : Field n k) (φ : E n → ℝ)
    (e : Fin (k+1) → E n) (y : E n) :
    ends β φ e (sample Γ Q (0,y),sample Γ Q (1,y)) =
      φ y * (weakPull Γ β (Q y) (fderiv ℝ Q y ∘ e) - weakPull Γ β y e) := by
  simp [ends,sample,weakPull,linearPath]

theorem flux_sample (Γ Q : E n → E n) (β : Field n k) (φ : E n → ℝ)
    (e : Fin (k+1) → E n) (s : ℝ) (y : E n) :
    flux β φ e (sample Γ Q (s,y)) =
      ∑ i : Fin (k+1), (-1:ℝ)^i.val * fderiv ℝ φ y (e i) *
        weakPull Γ β (linearPath Q s y)
          (Fin.cons (Q y-y) (linearPart Q s y ∘ e ∘ i.succAbove)) := by
  rfl

end
end Dar.Gibbs.Path
