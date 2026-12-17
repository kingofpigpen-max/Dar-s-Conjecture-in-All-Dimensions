module

public import Dar.GraphExcision
public import Dar.GraphCoefficients

@[expose] public section

/-!
# Degree of a sphere map preserving an acyclic open set

The graph argument gives the degree directly. Its only topological
inputs on the open set are nonemptiness and vanishing of real reduced
singular homology. No triangulation or boundary regularity is used.
-/

open Set Metric Module

namespace Dar.Vanishing

/-- If a self-map sends the closure of a nonempty acyclic open set
into that set and has no fixed points outside it, its degree is zero. -/
theorem degree_zero_of_acyclic {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Nontrivial V] (hd : 2 ≤ finrank ℝ V)
    {U : Set ↥(sphere (0 : V) 1)} (ho : IsOpen U) (hne : U.Nonempty)
    (ha : ∀ k, Subsingleton ((singular _).group k U))
    (H : C(sphere (0 : V) 1,sphere (0 : V) 1))
    (hi : MapsTo H (closure U) U) (hf : ∀ x, x ∉ U → H x ≠ x) :
    H.sphereDegree = 0 := by
  apply Graph.degree_zero hd H
  rw [show finrank ℝ V - 1 = (finrank ℝ V - 2) + 1 by omega]
  exact Graph.map_zero ho hne ha H hi hf _

end Dar.Vanishing
