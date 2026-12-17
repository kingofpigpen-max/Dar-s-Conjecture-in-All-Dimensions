module

public import Dar.FormCurveIntegral

@[expose] public section

/-!
# Differentiation on a spherical superlevel

The domain is fixed by the difference of the support functions.
For any positive level its closure lies in the region of joint
regularity. In particular the integrated first variation requires
no separate measurability or domination hypotheses.
-/

open TauCeti Module Metric Bundle Filter Set MeasureTheory
open scoped Manifold ContDiff RealInnerProductSpace Topology

namespace Dar.Forms.Projective.Pole

noncomputable section

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {n k : ℕ} [Fact (finrank ℝ W = n+1+1)] (o : Orientation ℝ W (Fin (n+1+1)))
  {H Z : W → ℝ} {p t : ℝ} {α : RoughForm (𝓡 (n+1)) (sphere (0 : W) 1) ℝ (k+1)}

theorem energy_regular (hH : Support H) (hZ : Support Z) (hp : p ∈ Icc (0 : ℝ) 1)
    (hα : IsSmoothForm (𝓡 (n+1)) 2 α) (u : sphere (0 : W) 1) (hu : 0 < onSphere (Z-H) u) :
    ∀ᶠ q in 𝓝 (p,u), CurveRegularAt (energy o H Z α) q := by
  have hh : 0 < ⟪(u : W),(u : W)⟫ := by
    rw [real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere,one_pow]
    norm_num
  have ho : IsOpen {v : sphere (0 : W) 1 | 0 < ⟪(u : W),(v : W)⟫} :=
    isOpen_lt continuous_const (continuous_const.inner continuous_subtype_val)
  have hf : IsOpen {v : sphere (0 : W) 1 | 0 < onSphere (Z-H) v} :=
    isOpen_lt continuous_const ((hH.difference hZ).onSphere_smooth (n := n)).continuous
  have hσ : ContinuousAt (fun q : ℝ × sphere (0 : W) 1 => (q.1,σ o u q.2)) (p,u) :=
    continuousAt_fst.prodMk ((σ_smooth o u hh).continuousAt.comp
      (f := Prod.snd) (x := (p,u)) continuousAt_snd)
  have hs := local_energy_smooth o hH hZ hα u (p,σ o u u) hp
  filter_upwards [hσ.eventually (hs.eventually (by simp)),
    (continuousAt_snd (p := (p,u))).eventually ((hf.inter ho).eventually_mem ⟨hu,hh⟩)]
    with q hq hv
  refine curveRegularAt_of_chart (σ := σ o u) (G := localEnergy o H Z α u)
    (σ_smooth o u hv.2).continuousAt hq ?_
  filter_upwards [(hf.inter ho).mem_nhds hv] with v h
  exact local_energy o hH hZ u v h.1 h.2

variable [MeasurableSpace W] [BorelSpace W]

def actionIntegral (H Z : W → ℝ) (t : ℝ)
    (α : RoughForm (𝓡 (n+1)) (sphere (0 : W) 1) ℝ (k+1)) (p : ℝ) : ℝ :=
  ∫ u in {u | t < onSphere (Z-H) u}, energy o H Z α u p ∂(roundMeasure W n)

theorem first_variation (hH : Support H) (hZ : Support Z) (hp : p ∈ Icc (0 : ℝ) 1)
    (ht : 0 < t) (hα : IsSmoothForm (𝓡 (n+1)) 2 α) :
    IntegrableOn (fun u => deriv (energy o H Z α u) p)
        {u | t < onSphere (Z-H) u} (roundMeasure W n) ∧
      HasDerivAt (actionIntegral o H Z t α)
        (∫ u in {u | t < onSphere (Z-H) u}, deriv (energy o H Z α u) p ∂(roundMeasure W n)) p := by
  let _ : IsContMDiffRiemannianBundle (𝓡 (n+1)) 0 (EuclideanSpace ℝ (Fin (n+1)))
      (fun x : sphere (0 : W) 1 => TangentSpace (𝓡 (n+1)) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  have hf := ((hH.difference hZ).onSphere_smooth (n := n)).continuous
  exact curve_integral (J := energy o H Z α)
    (isClosed_le (continuous_const (y := t)) hf).isCompact
    (measurableSet_lt measurable_const hf.measurable)
    (fun _ hu => le_of_lt hu) (fun u hu => energy_regular o hH hZ hp hα u (ht.trans_le hu))

variable [NeZero n]

theorem harmonic_variation (hH : Support H) (hZ : Support Z)
    (hr : ∀ u, onSphere (Z-H) u = 0 → mfderiv (𝓡 (n+1)) 𝓘(ℝ, ℝ) (onSphere (Z-H)) u ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝 0, 0 < t → ∀ p ∈ Icc (0 : ℝ) 1,
    ∀ α : RoughForm (𝓡 (n+1)) (sphere (0 : W) 1) ℝ (k+1),
      IsSmoothForm (𝓡 (n+1)) 2 α → Absolute o H Z p t α →
      (∀ u, t < onSphere (Z-H) u → mextDeriv α u = 0) → Coclosed o H Z p t α →
      ∃ I : ℝ, HasDerivAt (actionIntegral o H Z t α) I p ∧ I ≤ 0 := by
  filter_upwards [harmonic_slope (k := k) o hH hZ hr] with t h
  intro ht p hp α hα ha hd hc
  obtain ⟨hi,hv⟩ := first_variation o hH hZ hp ht hα
  exact ⟨_,hv,h ht p hp α hα ha hd hc hi⟩

end

end Dar.Forms.Projective.Pole
