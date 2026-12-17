module

public import Dar.FormLevelChart

@[expose] public section

/-!
# The absolute condition in overlapping charts

The metric normal transforms by the inverse projective scale.
Consequently contraction by that normal vanishes in every chart if
it vanishes in one chart at each boundary point.
-/

open Module Metric Filter TauCeti Set
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Dar.Forms.Projective

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {n k : ℕ}

theorem Fractional.normal_transform {f F H B r : V → ℝ} {g : V → V} {x : V}
    (h : Fractional r g x) (hi : (fderiv ℝ g x).IsInvertible)
    (hH : ContDiffAt ℝ 2 H (g x)) (hB : B =ᶠ[𝓝 x] r • (H ∘ g))
    (hf : DifferentiableAt ℝ f (g x)) (hF : F =ᶠ[𝓝 x] f ∘ g)
    (hb : ∀ v : V, v ≠ 0 → 0 < ⟪hessian B x v,v⟫)
    (hh : ∀ v : V, v ≠ 0 → 0 < ⟪hessian H (g x) v,v⟫) :
    r x • fderiv ℝ g x (levelNormal B F x) = levelNormal H f (g x) := by
  apply (hessian_invertible hh).injective
  apply ext_inner_right ℝ
  intro w
  obtain ⟨v,rfl⟩ := hi.surjective w
  have he := levelNormal_inner hb F v
  rw [hessian_inner,(hB.fderiv (𝕜 := ℝ)).fderiv_eq,h.hessian_transform hH,smul_eq_mul,
    hF.fderiv_eq,fderiv_comp x hf (h.regular.differentiableAt (by norm_num)),
    ContinuousLinearMap.comp_apply] at he
  rw [map_smul,real_inner_smul_left,hessian_inner,levelNormal_inner hh]
  exact he

namespace Section

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (D J : Section I M V n) {u : M} {f : M → ℝ}
  {α : RoughForm I M ℝ (k+1)}

def AbsoluteAt (f : M → ℝ) (α : RoughForm I M ℝ (k+1)) (u : M) : Prop :=
  (parameterPull D.P.ψ α (D.σ u)).curryLeft (levelNormal D.P.B (f ∘ D.P.ψ) (D.σ u)) = 0

omit [IsManifold I ∞ M] in
theorem absolute_transfer (hd : u ∈ D.U) (hj : u ∈ J.U) (hc : D.Compatible J u)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f) (ha : J.AbsoluteAt f α u) : D.AbsoluteAt f α u := by
  obtain ⟨_,r,hr,hdg,_,hB⟩ := hc
  let g := J.σ ∘ D.P.ψ
  have he : g (D.σ u) = J.σ u := by simp only [g,Function.comp_apply,D.right u hd]
  have hh : ContDiffAt ℝ 2 J.P.B (g (D.σ u)) :=
    he.symm ▸ (J.support u hj).of_le (by norm_num)
  have hn : ∀ v : V, v ≠ 0 → 0 < ⟪hessian J.P.B (g (D.σ u)) v,v⟫ :=
    he.symm ▸ J.convex u hj
  have hi : (fderiv ℝ g (D.σ u)).IsInvertible := by
    apply invertible_of_component_det D.P.b
    rw [hdg]
    exact inv_ne_zero (pow_ne_zero _ hr.positive.ne')
  have hf' : DifferentiableAt ℝ (f ∘ J.P.ψ) (g (D.σ u)) :=
    (contMDiffAt_iff_contDiffAt.mp ((hf _).comp _
      ((J.P.smooth _).of_le (by norm_num)))).differentiableAt (by norm_num)
  have hF : f ∘ D.P.ψ =ᶠ[𝓝 (D.σ u)] (f ∘ J.P.ψ) ∘ g := by
    have hψ : Tendsto D.P.ψ (𝓝 (D.σ u)) (𝓝 u) :=
      by simpa only [D.right u hd] using (D.P.smooth (D.σ u)).continuousAt.tendsto
    filter_upwards [hψ.eventually (J.right_near hj)] with v hv
    exact congrArg f hv.symm
  have ht := hr.normal_transform hi hh hB hf' hF (D.convex u hd) hn
  have hp := (D.pull_transition J hj hd α).self_of_nhds
  unfold AbsoluteAt at *
  rw [hp,ContinuousAlternatingMap.curryLeft_compContinuousLinearMap]
  have hz : (parameterPull J.P.ψ α (g (D.σ u))).curryLeft
      (fderiv ℝ g (D.σ u) (levelNormal D.P.B (f ∘ D.P.ψ) (D.σ u))) = 0 := by
    apply (smul_eq_zero_iff_right hr.positive.ne').mp
    rw [← map_smul,ht]
    change (parameterPull J.P.ψ α (g (D.σ u))).curryLeft
      (levelNormal J.P.B (f ∘ J.P.ψ) (g (D.σ u))) = 0
    rw [he,ha]
  erw [hz]
  rfl

end Section

namespace Pole

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [Fact (finrank ℝ W = n+1+1)] (o : Orientation ℝ W (Fin (n+1+1)))
  {H Z : W → ℝ} {t p : ℝ} {α : RoughForm (𝓡 (n+1)) (sphere (0 : W) 1) ℝ (k+1)}

omit [FiniteDimensional ℝ W] in
theorem pole_positive (u : sphere (0 : W) 1) (x : Plane n) : 0 < ⟪(u : W),(ψ o u x : W)⟫ := by
  change 0 < ⟪(u : W),(radius o u x)⁻¹ • lift o u x⟫
  rw [real_inner_smul_right,height,mul_one]
  exact inv_pos.mpr (radius_pos o u x)

theorem absolute_of_local (hH : Support H) (hZ : Support Z) (hp : p ∈ Icc (0 : ℝ) 1)
    (ht : 0 < t)
    (h : ∀ v, onSphere (Z-H) v = t → ∃ u : sphere (0 : W) 1,
      0 < ⟪(u : W),(v : W)⟫ ∧
      (parameterPull (ψ o u) α (σ o u v)).curryLeft (levelNormal
        ((H + p • (Z-H)) ∘ lift o u) (onSphere (Z-H) ∘ ψ o u) (σ o u v)) = 0) :
    Absolute o H Z p t α := by
  intro w x hx
  obtain ⟨u,hu,ha⟩ := h (ψ o w x) hx
  have hd := hH.difference hZ
  have hb := hH.segment hZ hp
  have hw' : ψ o w x ∈ (chart o w hd hb).U := ⟨ht.trans_le hx.ge,pole_positive o w x⟩
  have hu' : ψ o w x ∈ (chart o u hd hb).U := ⟨ht.trans_le hx.ge,hu⟩
  have he := Section.absolute_transfer (α := α) (chart o w hd hb) (chart o u hd hb)
    hw' hu' (compatible o w hd hb u _ hw' hu') hd.onSphere_smooth ha
  simpa only [Section.AbsoluteAt,chart,patch,σ_ψ] using he

end Pole

end

end Dar.Forms.Projective
