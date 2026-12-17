module

public import Dar.FormLpReflection
public import Dar.FormMollify

@[expose] public section

/-!
# An approximate identity on the half-space

Extend by reflection, convolve in the full space, and project onto
the invariant forms. We keep both the pointwise smooth representative
and the continuous operator on the space of equivalence classes.
-/

open Module Filter Set MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

namespace Dar.Forms.Halfspace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (e : E) {k : ℕ}
  {s : Set E} (hs : MeasurableSet s) (φ : ContDiffBump (0 : E))

def regular {r : ℝ} (hr : 0 < r) (a : Lp (Form E k) 2 (volume.restrict s)) :
    E → Form E k :=
  averageForm e (Kernel.mollify volume φ hr (doubleL e hs k a))

theorem regular_invariant {r : ℝ} (hr : 0 < r)
    (a : Lp (Form E k) 2 (volume.restrict s)) :
    pull (reflectionMap e) (regular e hs φ hr a) = regular e hs φ hr a :=
  average_invariant e _

theorem regular_smooth {r : ℝ} (hr : 0 < r) (a : Lp (Form E k) 2 (volume.restrict s)) :
    ContDiff ℝ ∞ (regular e hs φ hr a) :=
  average_smooth ((Kernel.rescale φ hr).hasCompactSupport_normed.contDiff_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) (Kernel.rescale φ hr).contDiff_normed
    ((Lp.memLp (doubleL e hs k a)).locallyIntegrable (by norm_num)))

def regularL {r : ℝ} (hr : 0 < r) (k : ℕ) :
    Lp (Form E k) 2 (volume.restrict s) →L[ℝ] FormLp E k :=
  (averageL e k).comp ((TauCeti.normedBumpLp (p := 2) ENNReal.ofNat_ne_top
    (Kernel.rescale φ hr) volume).comp (doubleL e hs k))

theorem regularL_eq {r : ℝ} (hr : 0 < r) (a : Lp (Form E k) 2 (volume.restrict s)) :
    regularL e hs φ hr k a =ᵐ[volume] regular e hs φ hr a := by
  apply averageL_eq
  have h := TauCeti.normedBumpLp_ae_eq_convolution (p := 2) ENNReal.ofNat_ne_top
    (Kernel.rescale φ hr) (Lp.memLp (doubleL e hs k a))
  rw [Lp.toLp_coeFn] at h
  exact h

theorem regularL_limit {r : ℕ → ℝ} (hr : ∀ i, 0 < r i) (ht : Tendsto r atTop atTop)
    (a : Lp (Form E k) 2 (volume.restrict s)) :
    Tendsto (fun i => regularL e hs φ (hr i) k a) atTop (𝓝 (doubleL e hs k a)) := by
  have h := TauCeti.tendsto_normedBumpLp (p := 2) ENNReal.ofNat_ne_top
    (phi := fun i => Kernel.rescale φ (hr i)) (tendsto_const_nhds.div_atTop ht)
    (doubleL e hs k a)
  have hl := ((averageL e k).continuous.tendsto _).comp h
  rw [average_double] at hl
  exact hl

theorem regularL_restrict_limit (hp : ∀ x ∈ s, 0 < ⟪e,x⟫)
    {r : ℕ → ℝ} (hr : ∀ i, 0 < r i) (ht : Tendsto r atTop atTop)
    (a : Lp (Form E k) 2 (volume.restrict s)) :
    Tendsto (fun i => restrictL s (regularL e hs φ (hr i) k a)) atTop (𝓝 a) := by
  have h := regularL_limit e hs φ hr ht a
  have hl := ((restrictL s).continuous.tendsto _).comp h
  rw [double_restrict e hs hp] at hl
  exact hl

end

end Dar.Forms.Halfspace
