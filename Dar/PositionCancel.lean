module

public import Dar.PositionFactors

@[expose] public section

/-!
# Cancellation of the constant boundary terms

The two mass identities cancel the constants in the limiting affine
test. Only the first contact mass multiplies the displacement.
-/

open MeasureTheory Set ConvexBody

namespace Dar.Boundary
open Competitor Perturbed

private theorem cancel {A B D δ k l d c m r M α : ℝ}
    (hk : A*k = D*d + δ*m) (hl : B*l = D*d + δ*r) (hc : c = m+r)
    (hd : 0 < δ) (hm : 0 < m)
    (h : D * (d * (2*M+α)) + δ * (c * (M+α)) ≤ A * (k*M) + B * (l*(M+α))) :
    α ≤ 0 := by
  rw [hc,← mul_assoc A,← mul_assoc B,hk,hl] at h
  apply nonpos_of_mul_nonpos_right _ (mul_pos hd hm)
  linarith only [h]

theorem position_cancel {n : ℕ} {w : ℝ} {K L C : ConvexBody (E n)} {P : Bodies n}
    {μ ν : Measure (U n)} (hn : 2 ≤ n) (hw : 1/2 < w) (hw' : w < 1)
    (pos : Position P K L C) (hp : (model.data w).Minimizer w n P)
    (hc : Contacts K L C μ ν) (hnz : μ ≠ 0) (α : ℝ)
    (hM : ∃ M : ℝ,
      ratio w 0 K L K L * ((areaMeasure (n-1) (K+L)).real univ * (2*M+α)) +
      (2*w-1)*(v K*v L)^w * ((areaMeasure (n-1) C).real univ * (M+α)) ≤
        prefactor w 0 K L / volume.real (K : Set (E n)) * ((areaMeasure (n-1) K).real univ * M) +
        prefactor w 0 K L / volume.real (L : Set (E n)) *
          ((areaMeasure (n-1) L).real univ * (M+α))) : α ≤ 0 := by
  have := hc.finite
  have := hc.symm.finite
  have : NeZero μ := ⟨hnz⟩
  obtain ⟨M,h⟩ := hM
  obtain ⟨hk,hl⟩ := mass_identities hn hw hw' pos hp hc
  have he : (areaMeasure (n-1) C).real univ = μ.real univ + ν.real univ := by
    have hs := hc.split
    rw [area,Convex.lpSurfaceAreaMeasure_one_eq_areaMeasure (by omega) C hc.inside] at hs
    rw [hs,measureReal_add_apply]
  have hi := pos.inside
  rw [pos.inter,interior_inter] at hi
  have hd : 0 < (2*w-1)*(v K*v L)^w := mul_pos (by linarith)
    (Real.rpow_pos_of_pos (mul_pos (v_pos ⟨0,hi.1⟩) (v_pos ⟨0,hi.2⟩)) _)
  exact cancel hk hl he hd measureReal_univ_pos h

end Dar.Boundary
