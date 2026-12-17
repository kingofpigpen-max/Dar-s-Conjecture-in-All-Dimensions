module

public import Dar.GibbsIdentity
public import Dar.GibbsWeak
public import Dar.WedgeDiagonal

@[expose] public section

/-!
# Weak convergence against bounded measurable exterior fields

Each coefficient of the exterior product with the radial differential
is a finite sum of scalar pairings. The derivative of the radial norm
is bounded, so the scalar weak convergence theorem applies directly.
-/

open Set MeasureTheory Filter Module TauCeti exteriorPower ConvexBody Topology TopologicalSpace
open scoped RealInnerProductSpace Pointwise Manifold

namespace Dar.Gibbs
open Competitor Boundary Boundary.Smoothing Vanishing

noncomputable section

variable {n k : ℕ} [NeZero n] {K Y : ConvexBody (E n)} {s : ℝ}
  {A D : Opens (U n)} {J : Set (U n)} {v : E n → E n}
  {α : E n → Form n (k+1)} {g : E n → ℝ}

private def Testing (O : Set (E n)) (f : ℝ → E n → ℝ) : Prop :=
  (∀ h : ℝ, 0 < h → IntegrableOn (f h) O) ∧
  Tendsto (fun h => ∫ y in O, f h y) (𝓝[>] 0) (𝓝 0)

omit [NeZero n] in
private theorem testing_sum {ι : Type} [Fintype ι] {O : Set (E n)} (f : ι → ℝ → E n → ℝ)
    (hf : ∀ i, Testing O (f i)) :
    Testing O (fun h y => ∑ i, f i h y) := by
  refine ⟨fun h hh => integrable_finsetSum _ (fun i _ => (hf i).1 h hh),?_⟩
  have ht := tendsto_finsetSum Finset.univ fun i _ => (hf i).2
  simp only [Finset.sum_const_zero] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact (integral_finsetSum Finset.univ (fun i _ => (hf i).1 h hh)).symm

omit [NeZero n] in
private theorem testing_congr {O : Set (E n)} {f g : ℝ → E n → ℝ}
    (hf : Testing O f) (he : ∀ h y, f h y = g h y) : Testing O g := by
  rw [← show f = g from funext fun h => funext (he h)]
  exact hf

variable [Fact (finrank ℝ (E n) = n-1+1)]
  (N : Neighborhood K v A D J) (H : Potential (potential K))
  (ha : Controlled (potential K) α g) (a : A) (η : closedForms (𝓡 (n-1)) A (k+1))
  (he : EqOn α (weakPull N.Γ (pull a η)) N.W)

include H ha he

private theorem coordinate_limit (e : Fin (k+1) → E n) {b : E n → ℝ}
    (hm : Measurable b) (hb : ∃ M : ℝ, ∀ y ∈ N.O, ‖b y‖ ≤ M) :
    Testing N.O (fun h y => b y * residual (potential K) h α e y) := by
  have hc : IsCompact (closure N.O) :=
    N.compact_W.of_isClosed_subset isClosed_closure N.sub_W
  refine ⟨?_,?_⟩
  · intro h hh
    obtain ⟨M,hM⟩ := hb
    have hi : IntegrableOn (residual (potential K) h α e) N.O :=
      (H.residual_integrable hh ha e hc).mono_set subset_closure
    exact hi.bdd_mul (c:=M) hm.aestronglyMeasurable
      ((ae_restrict_mem N.open_O.measurableSet).mono fun _ hy => hM _ hy)
  obtain ⟨M,hΓ⟩ := N.lip
  refine H.residual_limit ha e N.open_O (hc.isBounded.subset subset_closure) N.sub_W hΓ
    (radialCone_open (m:=n-1) A) N.image (fun _ hx => (pull_smooth_cone a η hx).contDiffWithinAt)
    (fun _ hx => pull_closed_cone a η hx) he ?_ hm hb
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds N.h_pos).filter_mono nhdsWithin_le_nhds] with h hh hh'
  exact N.mix_mem h ⟨hh,hh'.le⟩

private theorem inserted_limit (e : Fin (k+2) → E n) {b : E n → ℝ}
    (hm : Measurable b) (hb : ∃ M : ℝ, ∀ y ∈ N.O, ‖b y‖ ≤ M) :
    Testing N.O (fun h y => b y * ⟪insertOne (fderiv ℝ (fun x => ‖gradient (potential K) x‖) y)
      (ambient (potential K) h α y - raw α y),ιMulti ℝ (k+2) e⟫) := by
  let d := fderiv ℝ (fun x => ‖gradient (potential K) x‖)
  let c := fun i : Fin (k+2) => fun y => b y * ((-1:ℝ)^i.val * d y (e i))
  obtain ⟨M,hM⟩ := hb
  obtain ⟨L,hL⟩ := H.lip
  have hρ : LipschitzWith L (fun y => ‖gradient (potential K) y‖) := by
    have h := lipschitzWith_one_norm.comp hL
    rw [one_mul] at h
    exact h
  have hc (i) : Measurable (c i) :=
    hm.mul (measurable_const.mul ((show Continuous (fun d : E n →L[ℝ] ℝ => d (e i)) from
      continuous_id.clm_apply continuous_const).measurable.comp (measurable_fderiv ℝ _)))
  have hb' (i) : ∀ y ∈ N.O, ‖c i y‖ ≤ |M| * ((L:ℝ) * ‖e i‖) := by
    intro y hy
    unfold c
    rw [norm_mul,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
    exact mul_le_mul ((hM _ hy).trans (le_abs_self _)) (((d y).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hρ) (norm_nonneg _)))
      (norm_nonneg _) (abs_nonneg _)
  refine testing_congr (testing_sum (fun i h y =>
    c i y * residual (potential K) h α (e ∘ i.succAbove) y)
      (fun i => coordinate_limit N H ha a η he _ (hc i) ⟨_,hb' i⟩)) ?_
  intro h y
  rw [insertOne_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_sub_left,raw,inner_alternatingFormEquiv_symm_ιMulti,←mul_assoc]
  rfl

theorem field_limit {b : E n → Blade n (k+2)} (hm : Measurable b)
    (hb : ∃ M : ℝ, ∀ y ∈ N.O, ‖b y‖ ≤ M) :
    Tendsto (fun h => ∫ y in N.O, ⟪insertOne (fderiv ℝ (fun x => ‖gradient (potential K) x‖) y)
      (ambient (potential K) h α y - raw α y),b y⟫) (𝓝[>] 0) (𝓝 0) := by
  let B := Wedge.frame (Fin n) (k+2)
  let e := fun i : powersetCard (Fin n) (k+2) => (EuclideanSpace.basisFun (Fin n) ℝ) ∘ powersetCard.ofFinEmbEquiv.symm i
  let c := fun i y => ⟪B i,b y⟫
  obtain ⟨M,hM⟩ := hb
  have hc (i) : Measurable (c i) :=
    (show Continuous (fun z => ⟪B i,z⟫) from continuous_const.inner continuous_id).measurable.comp hm
  have hb' (i) : ∀ y ∈ N.O, ‖c i y‖ ≤ M := by
    intro y hy
    refine (norm_inner_le_norm _ _).trans ?_
    rw [B.orthonormal.1 i,one_mul]
    exact hM y hy
  let f := fun i h y => c i y * ⟪insertOne (fderiv ℝ (fun x => ‖gradient (potential K) x‖) y)
    (ambient (potential K) h α y - raw α y),ιMulti ℝ (k+2) (e i)⟫
  have ht := testing_sum f (fun i => inserted_limit N H ha a η he (e i) (hc i) ⟨_,hb' i⟩)
  suffices Testing N.O (fun h y => ⟪insertOne (fderiv ℝ (fun x => ‖gradient (potential K) x‖) y)
      (ambient (potential K) h α y - raw α y),b y⟫) from this.2
  refine testing_congr ht ?_
  intro h y
  conv_rhs => rw [← B.sum_repr (b y),inner_sum]
  apply Finset.sum_congr rfl
  intro i _
  have he' : B i = ιMulti ℝ (k+2) (e i) := Wedge.frame_eq i
  erw [real_inner_smul_right,B.repr_apply_apply]
  unfold f c
  rw [he']

end
end Dar.Gibbs
