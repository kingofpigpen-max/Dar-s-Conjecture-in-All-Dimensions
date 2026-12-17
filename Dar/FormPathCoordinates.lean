module

public import Dar.FormPathHarmonic

@[expose] public section

/-!
# Reading the first variation in a fixed chart

The frame used to define the density at the centre need not vary
continuously with the centre. On any overlap the same density can
be computed in a single fixed chart. The identity holds for every
real value of the parameter, including both sides of an endpoint.
-/

open TauCeti Module Metric Bundle Filter Set MeasureTheory
open scoped Manifold ContDiff RealInnerProductSpace Topology

namespace Dar.Forms.Projective

noncomputable section

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {n k : ℕ} [Fact (finrank ℝ W = n+1+1)] (o : Orientation ℝ W (Fin (n+1+1)))
  {α : RoughForm (𝓡 (n+1)) (sphere (0 : W) 1) ℝ (k+1)}

def Section.readEnergy (D : SphereSection W n)
    (α : RoughForm (𝓡 (n+1)) (sphere (0 : W) 1) ℝ (k+1)) (p : ℝ)
    (x : EuclideanSpace ℝ (Fin (n+1))) : ℝ :=
  D.P.F x ^ (k+2) * weightedPair D.P.b (hessian (D.P.B + p • D.P.F) x)
    (parameterPull D.P.ψ α x) (parameterPull D.P.ψ α x)

theorem Section.energy_transform {D J : SphereSection W n} {v : sphere (0 : W) 1}
    (hd : v ∈ D.U) (hj : v ∈ J.U) (hc : D.Compatible J v) (p : ℝ) :
    D.readEnergy α p (D.σ v) =
      (components D.P.b (fderiv ℝ (J.σ ∘ D.P.ψ) (D.σ v))).det * J.readEnergy α p (J.σ v) := by
  obtain ⟨hb,r,hr,hdg,hF,hB⟩ := hc
  let g := J.σ ∘ D.P.ψ
  have he : g (D.σ v) = J.σ v := by simp only [g,Function.comp_apply,D.right v hd]
  have hn : J.P.F (g (D.σ v)) ≠ 0 := he.symm ▸ (J.positive v hj).ne'
  have hH : ContDiffAt ℝ 2 (J.P.B + p • J.P.F) (g (D.σ v)) := by
    rw [he]
    exact ((J.support v hj).of_le (by norm_num)).add (contDiffAt_const.smul (J.defining v hj))
  have hs : D.P.B + p • D.P.F =ᶠ[𝓝 (D.σ v)] r • ((J.P.B + p • J.P.F) ∘ g) := by
    filter_upwards [hF,hB] with x hfx hbx
    change D.P.B x + p * D.P.F x = r x * (J.P.B (g x) + p * J.P.F (g x))
    change D.P.F x = r x * J.P.F (g x) at hfx
    change D.P.B x = r x * J.P.B (g x) at hbx
    rw [hfx,hbx]
    ring
  have hφ := (D.pull_transition J hj hd α).self_of_nhds
  dsimp only at hφ
  have ht := hr.energy_transform D.P.b hdg hF hH hs (parameterPull J.P.ψ α (g (D.σ v)))
  rw [chartEnergy_hessian D.P.b (D.positive v hd).ne',chartEnergy_hessian D.P.b hn] at ht
  unfold readEnergy
  rw [hφ,← he,← hb]
  exact ht

namespace Pole

variable [FiniteDimensional ℝ W] {H Z : W → ℝ}

def localEnergy (H Z : W → ℝ) (α : RoughForm (𝓡 (n+1)) (sphere (0 : W) 1) ℝ (k+1))
    (u : sphere (0 : W) 1) (q : ℝ × Plane n) : ℝ :=
  radius o u q.2 ^ (n+2) * (((Z-H) ∘ lift o u) q.2 ^ (k+2) *
    weightedPair (EuclideanSpace.basisFun (Fin (n+1)) ℝ)
      (hessian ((H ∘ lift o u) + q.1 • ((Z-H) ∘ lift o u)) q.2)
      (parameterPull (ψ o u) α q.2) (parameterPull (ψ o u) α q.2))

theorem local_energy (hH : Support H) (hZ : Support Z) (u v : sphere (0 : W) 1)
    (hv : 0 < onSphere (Z-H) v) (hu : 0 < ⟪(u : W),(v : W)⟫) (p : ℝ) :
    energy o H Z α v p = localEnergy o H Z α u (p,σ o u v) := by
  have hf := hH.difference hZ
  let D := chart o v hf hH
  let J := chart o u hf hH
  have hd : v ∈ D.U := mem_center o v hf hH hv
  have hj : v ∈ J.U := ⟨hv,hu⟩
  have he := Section.energy_transform (α := α) hd hj (compatible o v hf hH u v hd hj) p
  have hm := parameterJacobian_transition o (D := D) (J := J) rfl hd hj
  have h₀ : D.σ v = 0 := σ_self o v
  have h₁ : (J.σ ∘ D.P.ψ) (D.σ v) = J.σ v := by rw [Function.comp_apply,D.right v hd]
  have hjd : D.P.jacobian o.sphereOrientation (D.σ v) = 1 := by
    rw [h₀]
    exact jacobian_zero o v hf hH
  have hjj : J.P.jacobian o.sphereOrientation (J.σ v) = (radius o u (σ o u v) ^ (n+2))⁻¹ :=
    (radial o u hf hH).jacobian _
  rw [hjd,h₁,hjj,← div_eq_mul_inv,eq_div_iff (pow_ne_zero _ (radius_pos o u _).ne'),
    one_mul] at hm
  rw [← hm,h₀] at he
  have hz : D.P.F 0 = onSphere (Z-H) v := by
    change (Z-H) (lift o v 0) = _
    simp only [lift,map_zero,add_zero,onSphere]
  unfold Section.readEnergy at he
  rw [hz] at he
  exact he

end Pole

end

end Dar.Forms.Projective
