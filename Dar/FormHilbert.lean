module

public import Dar.FormEnergyCore
public import Dar.FormGraph

@[expose] public section

/-!
# Completion and weak minimization of the actual integral

Each positive level and each metric give a Hilbert space by
completion. Orthogonal projection onto the closure of the exact
perturbations produces a vector of least norm there. The value is
the infimum over the original smooth affine class.
-/

open TauCeti Module Metric Bundle Filter Set MeasureTheory
open scoped Manifold ContDiff RealInnerProductSpace Topology

namespace Dar.Forms

noncomputable section

universe u

structure EnergySpace (A : Type u) [AddCommGroup A] [Module ℝ A] (Q : A → ℝ) where
  Space : Type u
  [group : NormedAddCommGroup Space]
  [product : InnerProductSpace ℝ Space]
  [complete : CompleteSpace Space]
  embed : A →ₗ[ℝ] Space
  dense : DenseRange embed
  action : ∀ a, ‖embed a‖ ^ 2 = Q a

attribute [instance] EnergySpace.group EnergySpace.product EnergySpace.complete

namespace EnergySpace

variable {A : Type u} [AddCommGroup A] [Module ℝ A] {Q : A → ℝ}

def ofCore (C : PreInnerProductSpace.Core ℝ A) (he : ∀ a, C.inner a a = Q a) : EnergySpace A Q := by
  letI : PreInnerProductSpace.Core ℝ A := C
  letI : SeminormedAddCommGroup A := InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ)
  letI : InnerProductSpace ℝ A := InnerProductSpace.ofCore C
  refine { Space := UniformSpace.Completion A
           embed := UniformSpace.Completion.toComplₗᵢ.toLinearMap
           dense := UniformSpace.Completion.denseRange_coe
           action := ?_ }
  intro a
  change ‖(a : UniformSpace.Completion A)‖ ^ 2 = Q a
  rw [UniformSpace.Completion.norm_coe,← real_inner_self_eq_norm_sq]
  exact he a

variable (D : EnergySpace A Q) (S : Submodule ℝ A) (a : A)

def perturbations : Submodule ℝ D.Space := S.map D.embed

theorem infimum_eq :
    sInf (range (fun b : S => Q (a + b.val))) =
      leastEnergy (metricEnergy (D.perturbations S) (D.embed a)
        (fun _ => ContinuousLinearEquiv.refl ℝ D.Space)) 0 := by
  unfold leastEnergy
  congr 1
  ext r
  constructor
  · rintro ⟨b,rfl⟩
    refine ⟨⟨D.embed b.val,⟨b.val,b.prop,rfl⟩⟩,?_⟩
    change ‖D.embed a + D.embed b.val‖ ^ 2 = Q (a+b.val)
    rw [← D.action,map_add]
  · rintro ⟨⟨v,b,hb,rfl⟩,rfl⟩
    refine ⟨⟨b,hb⟩,?_⟩
    change Q (a + b) = ‖D.embed a + D.embed b‖ ^ 2
    rw [← D.action,map_add]

theorem weak_minimizer :
    ∃ b : (D.perturbations S).topologicalClosure,
      ‖D.embed a + b.val‖^2 = sInf (range (fun c : S => Q (a+c.val))) ∧
      ∀ d ∈ S, ⟪D.embed a + b.val,D.embed d⟫ = 0 := by
  let L : ℝ → D.Space ≃L[ℝ] D.Space := fun _ => .refl ℝ D.Space
  obtain ⟨b,hb,ho⟩ := weak_minimum (D.perturbations S) (D.embed a) L 0
  refine ⟨b,?_,fun d hd => ho _ ⟨d,hd,rfl⟩⟩
  rw [D.infimum_eq S a,← closure_leastEnergy,leastEnergy_eq _ hb]
  rfl

end EnergySpace

namespace Projective.Pole

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] {n : ℕ} [Fact (finrank ℝ W = n+1+1)]
  (o : Orientation ℝ W (Fin (n+1+1))) {H Z : W → ℝ} {p t : ℝ}

def integralSpace (k : ℕ) (hH : Support H) (hZ : Support Z) (hp : p ∈ Icc (0 : ℝ) 1)
    (ht : 0 < t) : EnergySpace (sections W n k)
      (fun a => actionIntegral o H Z t a.val p) :=
  EnergySpace.ofCore (energyCore o k hH hZ hp ht) (by
    intro a
    change (∫ u in {u | t < onSphere (Z-H) u}, pairing o H Z p a a u ∂(roundMeasure W n)) =
      actionIntegral o H Z t a.val p
    simp only [pairing_self,actionIntegral])

end Projective.Pole

end

end Dar.Forms
