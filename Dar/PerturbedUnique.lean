module

public import Dar.PerturbedRolling

@[expose] public section

/-!
# Uniqueness of the perturbed contact decomposition

Every term of the measure equation except the contact term is
invariant under translations. Its coefficient is strictly positive.
-/

open MeasureTheory ConvexBody Set
open scoped Pointwise ENNReal

namespace Dar.Perturbed
open Competitor

variable {n : ℕ} {w ε : ℝ} {K₀ L₀ K L C C' : ConvexBody (E n)}
    {μ ν μ' ν' : Measure (U n)} {x y : E n}

private theorem first_left (x : E n) (K L : ConvexBody (E n)) :
    first (x +ᵥ K) L = first K L := by
  simpa only [zero_vadd,first] using mixedQuermassintegral_vadd 0 x 0 K L

private theorem cancel_charges {a b c d : ℝ} (hd : 0 < d)
    (A B D : ConvexBody (E n))
    (he : charged a A + charged b B + ENNReal.ofReal d • μ + charged c D =
      charged a A + charged b B + ENNReal.ofReal d • μ' + charged c D) :
    μ = μ' := by
  have h := (Measure.add_left_inj (charged c D) _ _).mp he
  have hh := (Measure.add_right_inj (charged a A + charged b B) _ _).mp h
  ext s
  exact (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr hd).ne' ENNReal.ofReal_ne_top).mp
    (congrArg (fun m : Measure (U n) => m s) hh)

private theorem unique_left (hn : 2 ≤ n) (hw : 1/2 < w) (hw' : w < 1) (hε : 0 ≤ ε)
    (hm : Minimizer w ε K₀ L₀ K L) (hm' : Minimizer w ε K₀ L₀ (x +ᵥ K) (y +ᵥ L))
    (hk : (0 : E n) ∈ interior (K : Set (E n)))
    (hk' : (0 : E n) ∈ interior (↑(x +ᵥ K) : Set (E n)))
    (hc : Contacts K L C μ ν) (hc' : Contacts (x +ᵥ K) (y +ᵥ L) C' μ' ν') :
    μ = μ' := by
  have h₁ := hm.area_identity hn hw hw' hε hc hk
  have h₂ := hm'.area_identity hn hw hw' hε hc' hk'
  have hd : 0 < (2*w-1)*(v K*v L)^w := mul_pos (by linarith)
    (Real.rpow_pos_of_pos hm.toNormalized.product_pos _)
  simp only [charged,ratio,prefactor,ballFactor,T_vadd,Selection.sum_translate,Z_vadd,
    first_left,coe_vadd,Measure.real,measure_vadd,v_vadd,areaMeasure_vadd] at h₁ h₂
  exact cancel_charges hd (Z ε (K+L)) (unitBall n) K₀ (h₁.symm.trans h₂)

theorem Minimizer.contacts_unique (hm : Minimizer w ε K₀ L₀ K L)
    (hn : 2 ≤ n) (hw : 1/2 < w) (hw' : w < 1) (hε : 0 ≤ ε)
    (hm' : Minimizer w ε K₀ L₀ (x +ᵥ K) (y +ᵥ L))
    (hi : (C : Set (E n)) = (K : Set (E n)) ∩ L)
    (hi' : (C' : Set (E n)) = (↑(x +ᵥ K) : Set (E n)) ∩ ↑(y +ᵥ L))
    (hc : Contacts K L C μ ν) (hc' : Contacts (x +ᵥ K) (y +ᵥ L) C' μ' ν') :
    μ = μ' ∧ ν = ν' :=
  ⟨unique_left hn hw hw' hε hm hm' (interior_mono (hi.subset.trans inter_subset_left) hc.inside)
    (interior_mono (hi'.subset.trans inter_subset_left) hc'.inside) hc hc',
   unique_left hn hw hw' hε hm.swap hm'.swap
    (interior_mono (hi.subset.trans inter_subset_right) hc.inside)
    (interior_mono (hi'.subset.trans inter_subset_right) hc'.inside) hc.symm hc'.symm⟩

end Dar.Perturbed
