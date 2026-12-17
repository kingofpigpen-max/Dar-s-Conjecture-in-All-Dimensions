module

public import Dar.FormMirrorFrame
public import Dar.FormLocal

@[expose] public section

/-!
# Coordinates of a reflected input

We choose a representative which has its prescribed parity
everywhere and vanishes outside the patch and its reflection.
The estimates use only the L² equivalence class on the patch.
-/

open Module Filter Set MeasureTheory
open scoped Topology RealInnerProductSpace NNReal

namespace Dar.Forms.Halfspace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

structure Patch (e : E) where
  K : Set E
  s : Set E
  compact : IsCompact K
  measurable : MeasurableSet s
  inside : s ⊆ K
  positive : ∀ x ∈ s, 0 < ⟪e,x⟫

namespace Patch

variable {e : E} (P : Patch e) {k : ℕ}

abbrev Data (k : ℕ) := Lp (Form E k) 2 (volume.restrict P.s)

def doubled (a : P.Data k) : E → Form E k :=
  P.s.indicator a + pull (reflectionMap e) (P.s.indicator a)

theorem doubled_parity (a : P.Data k) (x : E) :
    P.doubled a (mirror e x) = pullCLM (reflectionMap e) k (P.doubled a x) := by
  ext v
  have he (x) : reflectionMap e (reflectionMap e x) = x := Submodule.reflection_reflection _ _
  have hv : reflectionMap e ∘ reflectionMap e ∘ v = v := funext fun i => he (v i)
  change (P.doubled a (reflectionMap e x)) v = (P.doubled a x) (reflectionMap e ∘ v)
  simp only [doubled,Pi.add_apply,pull,ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply,he,hv,add_comm]

theorem doubled_side (a : P.Data k) {x : E} (hx : x ∈ side e) :
    P.doubled a x = P.s.indicator a x := by
  have hn : reflectionMap e x ∉ P.s := by
    intro hm
    have h : 0 < ⟪e,mirror e x⟫ := P.positive _ hm
    rw [mirror_height] at h
    exact (not_lt_of_ge (neg_nonpos.mpr hx)) h
  rw [doubled,Pi.add_apply,pull,indicator_of_notMem hn]
  exact add_zero _

theorem doubled_eq (a : P.Data k) {x : E} (hx : x ∈ P.s) : P.doubled a x = a x := by
  rw [P.doubled_side a (P.positive x hx).le,indicator_of_mem hx]

theorem doubled_support (a : P.Data k) :
    Function.support (P.doubled a) ⊆ P.K ∪ mirror e '' P.K := by
  intro x hx
  by_contra hn
  have h₁ : x ∉ P.s := fun h => hn (Or.inl (P.inside h))
  have h₂ : reflectionMap e x ∉ P.s := fun h => hn (Or.inr
    ⟨mirror e x,P.inside h,Submodule.reflection_reflection _ _⟩)
  apply hx
  rw [doubled,Pi.add_apply,pull,indicator_of_notMem h₁,indicator_of_notMem h₂,zero_add]
  rfl

theorem doubled_mem (a : P.Data k) : MemLp (P.doubled a) 2 volume :=
  (memLp_congr_ae (doubleL_eq e P.measurable a)).mp (Lp.memLp _)

variable {ι : Type*} [Fintype ι] (F : Frame (pullCLM (reflectionMap e) k) ι)

def coeff (i : ι) (a : P.Data k) (x : E) := F.coord i (P.doubled a x)

theorem parity (i : ι) (a : P.Data k) (x : E) :
    P.coeff F i a (mirror e x) = F.sign i * P.coeff F i a x := by
  rw [coeff,P.doubled_parity,F.parity]
  rfl

theorem coeff_mem (i : ι) (a : P.Data k) :
    MemLp (P.coeff F i a) 2 volume :=
  (P.doubled_mem a).continuousLinearMap_comp (F.coord i)

theorem coeff_integrable (i : ι) (a : P.Data k) {f : E → ℝ} (hf : Continuous f) :
    Integrable (fun x => f x * P.coeff F i a x) := by
  have hc := P.compact.union (P.compact.image (mirror e).continuous)
  have hs : Function.support (fun x => f x * P.coeff F i a x) ⊆ P.K ∪ mirror e '' P.K := by
    intro x hx
    refine P.doubled_support a ?_
    intro h
    apply hx
    change f x * F.coord i (P.doubled a x) = 0
    rw [h,map_zero,mul_zero]
  exact (integrableOn_iff_integrable_of_support_subset hs).mp
    ((((P.coeff_mem F i a).locallyIntegrable (by norm_num)).continuous_smul hf).integrableOn_isCompact hc)

def coordL (i : ι) : P.Data k →L[ℝ] Lp ℝ 2 (volume : Measure E) :=
  ((F.coord i).compLpL 2 volume).comp (doubleL e P.measurable k)

theorem coordL_eq (i : ι) (a : P.Data k) : P.coordL F i a =ᵐ[volume] P.coeff F i a := by
  refine ((F.coord i).coeFn_compLpL (doubleL e P.measurable k a)).trans ?_
  exact (doubleL_eq e P.measurable a).fun_comp (F.coord i)

def component (i : ι) : Component e (P.Data k) where
  sign := F.sign i
  square := F.square i
  coeff := P.coeff F i
  parity := P.parity F i
  integrable a := by
    simpa only [one_mul] using P.coeff_integrable F i a (continuous_const (y := (1:ℝ)))
  mem := P.coeff_mem F i
  C := ‖P.coordL F i‖₊
  bound a := by
    refine le_trans ?_ ((P.coordL F i).le_opNorm a)
    rw [Lp.norm_def,eLpNorm_congr_ae (P.coordL_eq F i a)]
    exact ENNReal.toReal_mono (P.coeff_mem F i a).eLpNorm_ne_top
      (eLpNorm_restrict_le _ _ _ _)

end Patch

end

end Dar.Forms.Halfspace
