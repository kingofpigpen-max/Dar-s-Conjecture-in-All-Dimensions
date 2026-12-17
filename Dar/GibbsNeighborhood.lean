module

public import Dar.GibbsField
public import Dar.GibbsEnvelope
public import Dar.RayExtension

@[expose] public section

/-!
# Compact neighborhoods for a Gibbs regularization

The thin annulus of the gradient over the prescribed normals lies
in the open test region. The whole deformation stays in a compact
region on which the radial extension has its original values.
-/

open Set ConvexBody TopologicalSpace Metric
open scoped Pointwise RealInnerProductSpace

namespace Dar.Boundary.Smoothing
open Competitor Vanishing Gibbs

variable {n : ℕ}

structure Neighborhood (K : ConvexBody (E n)) (v : E n → E n)
    (A D : Opens (U n)) (J : Set (U n)) where
  Γ : E n → E n
  lip : ∃ M, LipschitzWith M Γ
  r : ℝ
  r_pos : 0 < r
  lift : ∀ y, r < gauge (K : Set (E n)) y → Γ y = v (Boundary.radial K y)
  O : Set (E n)
  W : Set (E n)
  B : Set (U n)
  open_O : IsOpen O
  compact_W : IsCompact W
  compact_B : IsCompact B
  sub_B : B ⊆ D
  sub_W : closure O ⊆ W
  base : ∀ y, ∀ t ∈ Icc (1:ℝ) 2, ∀ u ∈ J,
    gradient (potential K) y = t • u.val → y ∈ O
  a : ℝ
  b : ℝ
  a_pos : 0 < a
  a_le : a ≤ 1
  b_ge : 2 ≤ b
  annular : ∀ y ∈ W, ∃ u ∈ B, ∃ t ∈ Icc a b, gradient (potential K) y = t • u.val
  away : ∀ y ∈ W, r < gauge (K : Set (E n)) y
  image : MapsTo Γ W (radialCone A)
  h₀ : ℝ
  h_pos : 0 < h₀
  ε₀ : ℝ
  ε_pos : 0 < ε₀
  mix_mem : ∀ h ∈ Ioc (0:ℝ) h₀, ∀ z ∈ noiseBall n, ∀ s ∈ Icc (0:ℝ) 1,
    ∀ y ∈ closure O, mix (potential K) h s y z ∈ W
  radius_mem : ∀ h ∈ Ioc (0:ℝ) h₀, ∀ t ∈ Icc (1:ℝ) 2, ∀ z ∈ noiseBall n, ∀ u ∈ J,
    radiusMap (potential K) h (t,z) u.val ∈ W
  cone : ∀ h ∈ Ioc (0:ℝ) h₀, ∀ t ∈ Icc (1:ℝ) 2, ∀ z ∈ noiseBall n, ∀ u ∈ J,
    ∀ w : E n, dist w (Γ (radiusMap (potential K) h (t,z) u.val)) < ε₀ →
      ∀ s ∈ Icc (0:ℝ) 1, (1-s) • u.val+s • w ∈ radialCone A

def HasNeighborhood (n : ℕ) : Prop :=
  ∀ {K Y : ConvexBody (E n)} {s : ℝ}, (0:E n) ∈ interior (K : Set (E n)) →
  0 < s → K = Y+s • unitBall n → ∀ {A D : Opens (U n)} {J : Set (U n)},
  D ≤ A → IsCompact J → J ⊆ D → ∀ {v : E n → E n}, (∃ M, LipschitzWith M v) →
  (∀ z ∈ bundle K, z.1 ∈ D →
      ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 0 < a+b → a • z.1.val+b • v z.2 ∈ radialCone A) →
  Nonempty (Neighborhood K v A D J)

end Dar.Boundary.Smoothing
