module

public import Dar.FormParity
public import Dar.FormBoundaryKernel

@[expose] public section

/-!
# Absolute boundary conditions after reflection

Both normal contractions vanish after pulling a reflection-invariant
form back from a straightened chart. The same statement applies to
the scalar smoothing of each reflection eigencomponent.
-/

open Module Set Filter Submodule MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace

namespace Dar.Forms.Halfspace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e x : E} {k : ℕ} {f : E → ℝ} {N : E → E}

namespace FlatChart

variable (D : FlatChart e f N)

def restore (α : E → Form E k) (x : E) : Form E k :=
  (α (D.toOpenPartialHomeomorph x)).compContinuousLinearMap
    (fderiv ℝ D.toOpenPartialHomeomorph x)

theorem restore_smooth {α : E → Form E k} (hα : ContDiff ℝ ∞ α) (hx : x ∈ D.source) :
    ContDiffAt ℝ ∞ (D.restore α) x := by
  have h := D.smooth x hx
  exact ((ContinuousAlternatingMap.contDiff_compContinuousLinearMapCLM
    (𝕜 := ℝ) (E := E) (F := E) (G := ℝ) (ι := Fin k) ∞).contDiffAt.comp x
      (h.fderiv_right (m := ∞) (by simp))).clm_apply (hα.contDiffAt.comp x h)

theorem restore_normal {α : E → Form E (k+1)} (hx : x ∈ D.source) (hz : f x = 0)
    (ha : (α (D.toOpenPartialHomeomorph x)).curryLeft e = 0) :
    (D.restore α x).curryLeft (N x) = 0 := by
  rw [restore,ContinuousAlternatingMap.curryLeft_compContinuousLinearMap,
    D.normal x hx hz,map_smul,ha,smul_zero]
  rfl

theorem absolute {α : E → Form E (k+1)} (hα : ContDiff ℝ ∞ α)
    (hi : pull (reflectionMap e) α = α) (hx : x ∈ D.source) (hz : f x = 0) :
    (D.restore α x).curryLeft (N x) = 0 ∧ (extDeriv (D.restore α) x).curryLeft (N x) = 0 := by
  have hd := hα.differentiable (by simp) (D.toOpenPartialHomeomorph x)
  have he := (D.height x hx).trans hz
  refine ⟨D.restore_normal hx hz (invariant_boundary hi he),?_⟩
  have h : extDeriv (D.restore α) x = D.restore (extDeriv α) x :=
    extDeriv_pullback hd (D.smooth x hx) (by simp)
  rw [h]
  exact D.restore_normal hx hz (invariant_derivative hi hd he)

end FlatChart

def part (e : E) (σ : ℝ) (α : Form E k) : Form E k :=
  (2 : ℝ)⁻¹ • (α + σ • α.compContinuousLinearMap (reflectionMap e))

theorem part_split (e : E) (α : Form E k) :
    part e 1 α + part e (-1) α = α := by unfold part; module

theorem part_parity (e : E) {σ : ℝ} (hσ : σ * σ = 1) (α : Form E k) :
    (part e σ α).compContinuousLinearMap (reflectionMap e) = σ • part e σ α := by
  ext z
  have h : reflectionMap e ∘ reflectionMap e ∘ z = z := funext fun i => reflection_reflection _ _
  simp only [part,ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.add_apply,ContinuousAlternatingMap.smul_apply,smul_eq_mul,h]
  linear_combination -α (reflectionMap e ∘ z) / 2 * hσ

theorem invariant_component {σ : ℝ} (hσ : σ * σ = 1) (a : Form E k)
    {g : E → ℝ} (hg : ∀ x, g (mirror e x) = σ * g x) :
    pull (reflectionMap e) (fun x => g x • part e σ a) = fun x => g x • part e σ a := by
  funext x
  have hs (c : ℝ) : (c • part e σ a).compContinuousLinearMap (reflectionMap e) =
      c • (part e σ a).compContinuousLinearMap (reflectionMap e) := by ext; rfl
  simp only [pull,hs,part_parity e hσ,show reflectionMap e x = mirror e x from rfl,
    hg,smul_smul]
  rw [mul_comm σ (g x),mul_assoc,hσ,mul_one]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem smooth_component {σ : ℝ} (hσ : σ * σ = 1) (a : Form E (k+1))
    (D : FlatChart e f N) (φ : ContDiffBump (0 : E)) {r : ℝ} (hr : 0 < r)
    {g : E → ℝ} (hg : MemLp g 2 volume) (hx : x ∈ D.source) (hz : f x = 0) :
    let α := D.restore (fun u => smooth e σ φ hr g u • part e σ a)
    ContDiffAt ℝ ∞ α x ∧ (α x).curryLeft (N x) = 0 ∧
      (extDeriv α x).curryLeft (N x) = 0 := by
  have hc : ContDiff ℝ ∞ (fun u => smooth e σ φ hr g u • part e σ a) :=
    (smooth_contDiff e (σ := σ) φ hr hg).smul contDiff_const
  have hp (u : E) : smooth e σ φ hr g (mirror e u) = σ * smooth e σ φ hr g u :=
    Kernel.project_parity (mirror e).toContinuousLinearEquiv σ
      (fun _ => reflection_reflection _ _) hσ _ _
  exact ⟨D.restore_smooth hc hx,D.absolute hc (invariant_component hσ a hp) hx hz⟩

end

end Dar.Forms.Halfspace
