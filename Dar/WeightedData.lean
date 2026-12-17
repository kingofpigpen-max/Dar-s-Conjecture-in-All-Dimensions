module

public import Dar.WeightedSkew

@[expose] public section

/-!
# The two integrands with a covector factor

The space and time samples stay in a compact subset of the domain
of the form. Each integrand depends continuously on these samples
and linearly on the additional covector.
-/

open Set MeasureTheory Filter Topology Metric
open scoped ContDiff NNReal

namespace Dar.Gibbs
open Competitor

noncomputable section

namespace Weighted

variable {n k : ℕ}
open Dar.Gibbs.Path

variable {Γ Q : E n → E n} {J U : Set (E n)} {K : ℝ≥0}
  {β : Field n k} {φ ψ : E n → ℝ} {e : Fin (k+2) → E n}
  {L : Set (Data n)}

abbrev Covector (n : ℕ) := E n →L[ℝ] ℝ

theorem compact_samples (hJ : IsCompact J) (hU : IsOpen U)
    (hΓ : LipschitzWith K Γ) (hQ : LocallyLipschitz Q)
    (hpath : ∀ s ∈ interval, ∀ y ∈ J, Γ (linearPath Q s y) ∈ U) :
    ∃ L : Set (Data n), IsCompact L ∧ (∀ p ∈ L, p.2.2.1 ∈ U) ∧
      MapsTo (sample Γ Q) (interval ×ˢ J) L := by
  obtain ⟨q,M,hq,he⟩ := lipschitz_extension hJ hQ
  have hp (s : ℝ) (y) (hy : y ∈ J) : linearPath q s y = linearPath Q s y := by
    rw [linearPath,linearPath,(he y hy).self_of_nhds]
  have H : Limit J U Γ q (fun _ => Γ) (fun _ => q) K M := by
    refine ⟨hJ,hU,hΓ,hq,fun s hs y hy => ?_,fun _ => hΓ,fun _ => hq,
      Metric.tendstoUniformly_iff.mpr fun _ hε => Eventually.of_forall fun _ _ => by simpa using hε,
      Metric.tendstoUniformly_iff.mpr fun _ hε => Eventually.of_forall fun _ _ => by simpa using hε⟩
    rw [hp _ _ hy]
    exact hpath _ hs _ hy
  obtain ⟨L,hL,hlu,h⟩ := H.compact_data
  refine ⟨L,hL,hlu,?_⟩
  rintro ⟨s,y⟩ ⟨hs,hy⟩
  have hx : sample Γ Q (s,y) = sample Γ q (s,y) := by
    simp only [sample,hp _ _ hy,(he y hy).self_of_nhds,(he y hy).fderiv_eq]
  rw [hx]
  exact h.exists.choose_spec ⟨hs,hy⟩

def lhs (β : Field n k) (φ : E n → ℝ) (e : Fin (k+2) → E n)
    (p : (Data n × Data n) × Covector n) :=
  ∑ i : Fin (k+2), (-1:ℝ)^i.val * p.2 (e i) * ends β φ (e ∘ i.succAbove) p.1

def rhs (β : Field n k) (φ : E n → ℝ) (e : Fin (k+2) → E n)
    (p : Data n × Covector n) :=
  ∑ i : Fin (k+2), (-1:ℝ)^i.val * fderiv ℝ φ p.1.1.2 (e i) *
    ∑ j : Fin (k+1), (-1:ℝ)^j.val * p.2 (e (i.succAbove j)) *
      β p.1.2.2.1 (p.1.2.2.2 ∘ frame (e ∘ i.succAbove) j p.1)

theorem lhs_cont (hβ : ContinuousOn β U) (hφ : Continuous φ)
    (hlu : ∀ p ∈ L, p.2.2.1 ∈ U) (B : Set (Covector n)) :
    ContinuousOn (lhs β φ e) ((L ×ˢ L) ×ˢ B) := by
  refine continuousOn_finsetSum _ (fun i _ => ?_)
  exact (continuous_const.mul (continuous_snd.clm_apply continuous_const)).continuousOn.mul
    ((ends_continuous hβ hφ _ hlu).comp continuous_fst.continuousOn fun _ h => h.1)

theorem rhs_cont (hβ : ContinuousOn β U) (hφ : ContDiff ℝ ∞ φ)
    (hlu : ∀ p ∈ L, p.2.2.1 ∈ U) (B : Set (Covector n)) :
    ContinuousOn (rhs β φ e) (L ×ˢ B) := by
  have hc := hφ.continuous_fderiv (by simp)
  refine continuousOn_finsetSum _ fun i _ => ?_
  refine (continuous_const.mul ((hc.comp continuous_fst.fst.snd).clm_apply
      continuous_const)).continuousOn.mul (continuousOn_finsetSum _ fun j _ => ?_)
  have h : Continuous (fun p : Data n × Covector n => p.1.2.2.2 ∘ frame (e ∘ i.succAbove) j p.1) :=
    continuous_pi fun l => continuous_fst.snd.snd.snd.clm_apply
      (((continuous_apply l).comp (frame_continuous _ j)).comp continuous_fst)
  exact (continuous_const.mul (continuous_snd.clm_apply continuous_const)).continuousOn.mul
    ((hβ.comp continuous_fst.snd.snd.fst.continuousOn (fun p (hp : p ∈ L ×ˢ B) => hlu p.1 hp.1)).eval h.continuousOn)

theorem lhs_eq (Γ Q : E n → E n) (β : Field n k) (φ ψ : E n → ℝ)
    (e : Fin (k+2) → E n) (y : E n) :
    lhs β φ e ((sample Γ Q (0,y),sample Γ Q (1,y)),fderiv ℝ ψ y) =
      φ y * ∑ i : Fin (k+2), (-1:ℝ)^i.val * fderiv ℝ ψ y (e i) *
        (weakPull Γ β (Q y) (fderiv ℝ Q y ∘ e ∘ i.succAbove) -
          weakPull Γ β y (e ∘ i.succAbove)) := by
  rw [lhs,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ends_sample,mul_left_comm]

theorem rhs_eq (Γ Q : E n → E n) (β : Field n k) (φ ψ : E n → ℝ)
    (e : Fin (k+2) → E n) (s : ℝ) (y : E n) :
    rhs β φ e (sample Γ Q (s,y),fderiv ℝ ψ y) =
      ∑ i : Fin (k+2), (-1:ℝ)^i.val * fderiv ℝ φ y (e i) *
        ∑ j : Fin (k+1), (-1:ℝ)^j.val * fderiv ℝ ψ y ((e ∘ i.succAbove) j) *
          weakPull Γ β (linearPath Q s y)
            (Fin.cons (Q y-y) (linearPart Q s y ∘ e ∘ i.succAbove ∘ j.succAbove)) :=
  rfl

def Formula (Γ Q : E n → E n) (β : Field n k) (φ ψ : E n → ℝ)
    (e : Fin (k+2) → E n) (J : Set (E n)) : Prop :=
  (∫ y in J, lhs β φ e ((sample Γ Q (0,y),sample Γ Q (1,y)),fderiv ℝ ψ y)) =
    ∫ s in interval, ∫ y in J, rhs β φ e (sample Γ Q (s,y),fderiv ℝ ψ y)

end Weighted

end

end Dar.Gibbs
