module

public import Dar.FormLocalCore

@[expose] public section

/-!
# Zero extension in L²

Use the restriction measure on the original Euclidean space. This
lets us extend a local equivalence class by zero without a change
of domain or a preferred value on the boundary.
-/

open Module Filter Set MeasureTheory
open scoped Topology

namespace Dar.Forms.Halfspace

noncomputable section

variable {E Y : Type*} [MeasurableSpace E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {μ : Measure E} {s : Set E} (hs : MeasurableSet s)

def zeroLp (hs : MeasurableSet s) (f : Lp Y 2 (μ.restrict s)) : Lp Y 2 μ :=
  ((memLp_indicator_iff_restrict hs.nullMeasurableSet).mpr (Lp.memLp f)).toLp _

omit [NormedSpace ℝ Y] in
theorem zeroLp_eq (f : Lp Y 2 (μ.restrict s)) : zeroLp hs f =ᵐ[μ] s.indicator f :=
  MemLp.coeFn_toLp _

omit [NormedSpace ℝ Y] in
theorem zeroLp_norm (f : Lp Y 2 (μ.restrict s)) : ‖zeroLp hs f‖ = ‖f‖ := by
  rw [zeroLp,Lp.norm_toLp,eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet,Lp.norm_def]

def zeroL (hs : MeasurableSet s) :
    Lp Y 2 (μ.restrict s) →ₗᵢ[ℝ] Lp Y 2 μ where
  toFun := zeroLp hs
  norm_map' := zeroLp_norm hs
  map_add' f g := by
    apply Lp.ext
    have h := (ae_eq_restrict_iff_indicator_ae_eq hs).mp (Lp.coeFn_add f g)
    refine (zeroLp_eq hs _).trans (h.trans ?_)
    refine EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm
    filter_upwards [zeroLp_eq hs f,zeroLp_eq hs g] with x hf hg
    rw [Pi.add_apply,hf,hg]
    by_cases hx : x ∈ s
    · simp only [indicator_of_mem hx,Pi.add_apply]
    · simp only [indicator_of_notMem hx,add_zero]
  map_smul' c f := by
    apply Lp.ext
    have h := (ae_eq_restrict_iff_indicator_ae_eq hs).mp (Lp.coeFn_smul c f)
    refine (zeroLp_eq hs _).trans (h.trans ?_)
    refine EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm
    filter_upwards [zeroLp_eq hs f] with x hf
    rw [Pi.smul_apply,hf]
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx,indicator_of_mem hx,Pi.smul_apply,RingHom.id_apply]
    · rw [indicator_of_notMem hx,indicator_of_notMem hx,smul_zero]

def restrictLp (s : Set E) (f : Lp Y 2 μ) : Lp Y 2 (μ.restrict s) :=
  ((Lp.memLp f).restrict s).toLp _

omit [NormedSpace ℝ Y] in
theorem restrictLp_eq (s : Set E) (f : Lp Y 2 μ) :
    restrictLp s f =ᵐ[μ.restrict s] (f : E → Y) := MemLp.coeFn_toLp _

def restrictL (s : Set E) : Lp Y 2 μ →L[ℝ] Lp Y 2 (μ.restrict s) :=
  LinearMap.mkContinuous
    { toFun := restrictLp s
      map_add' := by
        intro f g
        apply Lp.ext
        refine (restrictLp_eq s _).trans (EventuallyEq.trans (ae_restrict_of_ae (Lp.coeFn_add f g)) ?_)
        refine EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm
        filter_upwards [restrictLp_eq s f,restrictLp_eq s g] with x hf hg
        rw [Pi.add_apply,Pi.add_apply,hf,hg]
      map_smul' := by
        intro c f
        apply Lp.ext
        refine (restrictLp_eq s _).trans (EventuallyEq.trans (ae_restrict_of_ae (Lp.coeFn_smul c f)) ?_)
        refine EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm
        filter_upwards [restrictLp_eq s f] with x hf
        rw [Pi.smul_apply,Pi.smul_apply,hf,RingHom.id_apply] }
    1 (fun f => by
      change ‖restrictLp s f‖ ≤ _
      rw [restrictLp,Lp.norm_toLp,one_mul,Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.memLp f).eLpNorm_ne_top (eLpNorm_restrict_le _ _ _ _))

end

end Dar.Forms.Halfspace
