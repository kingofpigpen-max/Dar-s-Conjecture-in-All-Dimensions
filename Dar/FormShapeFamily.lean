module

public import Dar.FormLevelNormal

@[expose] public section

/-!
# Continuity of the level geometry

All spatial derivatives below are taken with the support parameter
fixed. Joint continuity in the parameter and the chart coordinates
allows a single level to be used throughout the deformation.
-/

open Module ContinuousLinearMap Filter
open scoped RealInnerProductSpace Topology

namespace Dar.Forms.Projective

noncomputable section

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {p : ℝ × V} {F f : V → ℝ} {B : ℝ → V → ℝ}

omit [FiniteDimensional ℝ V] in
theorem partial_contDiff {m n : WithTop ℕ∞} {G : ℝ → V → W}
    (hG : ContDiffAt ℝ n (Function.uncurry G) p) (hm : m + 1 ≤ n) :
    ContDiffAt ℝ m (fun q : ℝ × V => fderiv ℝ (G q.1) q.2) p := by
  have h : ContDiffAt ℝ n (Function.uncurry (fun q : ℝ × V => G q.1)) (p,p.2) := by
    let e : (ℝ × V) × V → ℝ × V := fun z => (z.1.1,z.2)
    have he : ContDiffAt ℝ n e (p,p.2) := by unfold e; fun_prop
    exact hG.comp (p,p.2) he
  exact h.fderiv contDiffAt_snd hm

theorem hessian_family (hB : ContDiffAt ℝ 3 (Function.uncurry B) p) :
    ContDiffAt ℝ 1 (fun q : ℝ × V => hessian (B q.1) q.2) p := by
  let D := (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hd : ContDiffAt ℝ 2 (Function.uncurry (fun t => fderiv ℝ (B t))) p :=
    partial_contDiff hB (by norm_num)
  have hdd := partial_contDiff (G := fun t => fderiv ℝ (B t)) (m := 1) hd (by norm_num)
  unfold hessian tensor
  simp only [inv_one,one_smul]
  exact (contDiffAt_const (c := D)).clm_comp hdd

theorem normal_family (hB : ContDiffAt ℝ 3 (Function.uncurry B) p)
    (hf : ContDiffAt ℝ 2 f p.2)
    (hp : ∀ v : V, v ≠ 0 → 0 < ⟪hessian (B p.1) p.2 v,v⟫) :
    ContDiffAt ℝ 1 (fun q : ℝ × V => levelNormal (B q.1) f q.2) p := by
  let D := (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).comp p contDiffAt_snd
  have hh := (hessian_invertible hp).contDiffAt_map_inverse.comp p (hessian_family hB)
  exact (hh.clm_apply (D.contDiff.contDiffAt.comp p hd)).neg

theorem shape_family (hB : ContDiffAt ℝ 3 (Function.uncurry B) p)
    (hF : ContDiffAt ℝ 1 F p.2) (hf : ContDiffAt ℝ 2 f p.2)
    (hp : ∀ v : V, v ≠ 0 → 0 < ⟪hessian (B p.1) p.2 v,v⟫) :
    ContinuousAt (fun q : ℝ × V => shape F (levelNormal (B q.1) f) q.2 1) p := by
  have hn := normal_family hB hf hp
  have hd := (partial_contDiff (G := fun t => levelNormal (B t) f)
    (m := 0) hn (by norm_num)).continuousAt
  have h₁ := (hF.fderiv_right (m := 0) (by norm_num)).continuousAt.comp continuousAt_snd
  have h₂ := hF.continuousAt.comp continuousAt_snd
  exact (continuousAt_const (y := (1 : ℝ))).smul ((h₂.smul hd).sub
    ((h₁.clm_apply hn.continuousAt).smul (continuousAt_const (y := ContinuousLinearMap.id ℝ V))))

theorem shapeValue_family (hB : ContDiffAt ℝ 3 (Function.uncurry B) p)
    (hF : ContDiffAt ℝ 1 F p.2) (hf : ContDiffAt ℝ 2 f p.2)
    (hp : ∀ v : V, v ≠ 0 → 0 < ⟪hessian (B p.1) p.2 v,v⟫) (v : V) :
    ContinuousAt (fun q : (ℝ × V) × V => shapeValue F (B q.1.1) f q.1.2 q.2) (p,v) := by
  have hh := (hessian_family hB).continuousAt
  have hs := shape_family hB hF hf hp
  exact ((hh.comp (continuousAt_fst (p := (p,v)))).clm_apply continuousAt_snd).inner (𝕜 := ℝ)
    ((hs.comp (continuousAt_fst (p := (p,v)))).clm_apply continuousAt_snd)

end

end Dar.Forms.Projective
