module

public import Dar.FormCoreKernel

@[expose] public section

/-!
# A finite sum of local commutators

The comparison test can depend on the patch and the scale, but
is chosen before the input field. Its finite sum is again a
single admissible test for every input.
-/

open Filter Set
open scoped RealInnerProductSpace Topology

namespace Dar.Forms.EnergySpace

noncomputable section

variable {A B : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
  {Q : A → ℝ} {P : B → ℝ} (X : EnergySpace A Q) (R : EnergySpace B P)
  (T : B →ₗ[ℝ] X.Space) {ι : Type*} [Fintype ι]

def PatchEstimate (J : ∀ r : ℝ, 0 < r → A → A) : Prop :=
  ∃ C : ℝ, ∀ r hr y, ∃ z : B, ∀ a : A,
    |⟪X.embed (J r hr a),T y⟫ - ⟪X.embed a,T z⟫| ≤ C * ‖X.embed a‖ * ‖R.embed y‖

theorem patch_sum (J : ι → ∀ r : ℝ, 0 < r → A → A)
    (h : ∀ i, X.PatchEstimate R T (J i)) :
    X.PatchEstimate R T (fun r hr a => ∑ i, J i r hr a) := by
  unfold PatchEstimate at h ⊢
  choose C hC using h
  refine ⟨∑ i, C i,fun r hr y => ?_⟩
  choose z hz using fun i => hC i r hr y
  refine ⟨∑ i, z i,fun a => ?_⟩
  rw [map_sum,map_sum,sum_inner,inner_sum,← Finset.sum_sub_distrib,
    Finset.sum_mul,Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hz i a)
theorem kernel_of_patches (D : Submodule ℝ (A × B)) (J : ι → ∀ r : ℝ, 0 < r → A → A)
    (h : ∀ i, X.PatchEstimate R T (J i))
    (f : ∀ r : ℝ, 0 < r → X.Space → A)
    (he : ∀ r hr a, f r hr (X.embed a) = ∑ i, J i r hr a)
    (hd : ∀ r hr x, ∃ z, (f r hr x,z) ∈ D)
    (hc : ∀ r hr, Continuous (fun x => X.embed (f r hr x)))
    (hl : ∀ (r : ℕ → ℝ) (hr : ∀ i, 0 < r i), Tendsto r atTop atTop →
      ∀ x, Tendsto (fun i => X.embed (f (r i) (hr i) x)) atTop (𝓝 x)) :
    Nonempty (X.CoreKernel R D T) := by
  let r (i : ℕ) : ℝ := (↑(i+1):ℝ)
  have hr (i : ℕ) : 0 < r i := by unfold r; positivity
  have ht : Tendsto r atTop atTop := tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  obtain ⟨C,hC⟩ := X.patch_sum R T J h
  refine ⟨⟨fun j => f (r j) (hr j),fun j => hd _ (hr j),fun j => hc _ (hr j),hl r hr ht,C,?_⟩⟩
  intro j y
  obtain ⟨z,hz'⟩ := hC (r j) (hr j) y
  refine ⟨z,fun a => ?_⟩
  rw [he]
  exact hz' a

end

end Dar.Forms.EnergySpace
