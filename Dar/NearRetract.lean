module

public import Dar.Singular

@[expose] public section

/-!
# Retractions defined near a closed set

The deformation need only be defined on an open neighborhood of K.
It stays in K on points of K, and fixes the image of j throughout.
These conditions allow its use on neighborhood cohomology of pairs.
-/

open Set

namespace Dar.Vanishing

/-- A retraction and its homotopy on a neighborhood of K and the image of j. -/
def NearRetract {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (j : C(Y,X)) (K : Set X) : Prop :=
  ∃ G : Set X, IsOpen G ∧ K ⊆ G ∧
    ∃ (h : ∀ y, j y ∈ G) (r : C(↥G,Y)), (∀ y, r ⟨j y,h y⟩ = y) ∧
      ∃ H : (j.comp r).Homotopy (ContinuousMap.subtypeVal G),
        (∀ t (x : G), x.val ∈ K → H (t,x) ∈ K) ∧ ∀ t y, H (t,⟨j y,h y⟩) = j y

end Dar.Vanishing
