module

public import Dar.FormNormalEstimate
public import Dar.SmoothMinimum

@[expose] public section

/-!
# The smooth inequality used in the approximation by parallel bodies
-/

open Module

namespace Dar.Boundary.Smoothing

open Competitor

variable {m : ℕ} [Fact (finrank ℝ (E (m+1+1)) = m+1+1)] [NeZero m]

theorem smoothEstimate (o : Orientation ℝ (E (m+1+1)) (Fin (m+1+1))) :
    SmoothEstimate o := by
  intro A H Z hH hZ hs hz hA hr k _ S hc hi
  exact Forms.Projective.Pole.normal_estimate o hH hZ hs hz hA hr hc hi

end Dar.Boundary.Smoothing
