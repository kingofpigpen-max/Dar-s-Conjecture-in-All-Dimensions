module

public import Dar.TransverseFactor
public import Dar.AffineMidpoint

@[expose] public section

/-!
# Data at a fixed normal

The parameter belongs to X and the integration variable to Y.
The map T carries the ambient space G onto the fixed section
space F. All statements concern a single normal, so neither a
dimension nor a basis needs to be chosen measurably here.
-/

open Set MeasureTheory
open scoped RealInnerProductSpace

namespace Dar.Transverse
open Prekopa

structure Sheet (G X Y F : Type) [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] where
  O : Set (X × Y)
  A : X × Y → Operator F
  f : X × Y → ℝ
  T : G →ₗ[ℝ] F
  x : X
  y : X
  o : X × Y
  joint : Joint O A
  compact : IsCompact (closure O)
  smooth : ContDiffOn ℝ 2 f O
  pos : ∀ z ∈ O, 0 < f z
  concave : ∀ t : ℝ, 0 ≤ t → ConcaveOn ℝ O
    (fun z => Real.log (f z * LinearMap.det (1 + t • (A z).toLinearMap)))
  surj : Function.Surjective T
  left : x ∈ Prod.fst '' O
  right : y ∈ Prod.fst '' O
  base : o ∈ O

namespace Sheet

variable {G X Y F : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] (S : Sheet G X Y F)
  [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] [FiniteDimensional ℝ X]
  [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] {k : ℕ}

noncomputable abbrev space := LinearMap.range (S.A S.o).toLinearMap

def Midpoint : Prop :=
  ∀ x ∈ S.O, ∀ y ∈ S.O, radius S.space S.A (midpoint ℝ x y) =
    midpoint ℝ (radius S.space S.A x) (radius S.space S.A y)

omit [FiniteDimensional ℝ G] [MeasurableSpace Y] [BorelSpace Y] in
theorem Midpoint.extension {S : Sheet G X Y F} (h : S.Midpoint) :
    ∃ R : X × Y →ᴬ[ℝ] Operator S.space, EqOn R (radius S.space S.A) S.O :=
  extend_midpoint S.joint.isOpen S.joint.convex (S.joint.radius_continuous S.base) h

noncomputable def form (x : X) (v : ⋀[ℝ]^k G) : ℝ :=
  ∫ t in fiber S.O x, S.f (x,t) *
    ⟪exteriorPower.map k (S.A (x,t)).toLinearMap (exteriorPower.map k S.T v),
      exteriorPower.map k S.T v⟫

def Represents (w : ℝ) (r : ℕ) (U V D : Operator (↥(⋀[ℝ]^k G))) : Prop :=
  (∀ v, ⟪U v,v⟫ = (1-w)^r * S.form S.x v) ∧
  (∀ v, ⟪V v,v⟫ = w^r * S.form S.y v) ∧
  (∀ v, ⟪D v,v⟫ = S.form ((1-w) • S.x+w • S.y) v)

end Sheet

end Dar.Transverse
