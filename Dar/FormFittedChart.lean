module

public import Dar.FormCompactChart
public import Dar.FormCompactPole

@[expose] public section

/-!
# Charts on the closed superlevel

Near its boundary we use the defining function as last coordinate.
At an interior point a translated chart has image in the positive
half-space. In either case a neighborhood of the center lies in the
region where the energy is nonsingular.
-/

open Module Metric Filter TauCeti Set
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Dar.Forms.Projective.Pole

open Halfspace

noncomputable section

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {n k : ℕ} [Fact (finrank ℝ W = n+1+1)] (o : Orientation ℝ W (Fin (n+1+1)))
  {F B H Z : W → ℝ} {t p : ℝ} (u : sphere (0 : W) 1) {e : Plane n}

structure Fitted (F B : W → ℝ) (t : ℝ) (e : Plane n) where
  f : Plane n → ℝ
  D : FlatChart e f (levelNormal (B ∘ lift o u) (onSphere F ∘ ψ o u))
  origin : 0 ∈ D.source
  positive : ∀ x ∈ D.source, 0 < onSphere F (ψ o u x)
  side : ∀ x ∈ D.source, 0 < f x ↔ t < onSphere F (ψ o u x)
  boundary : ∀ x ∈ D.source, f x = 0 ↔ onSphere F (ψ o u x) = t

variable [FiniteDimensional ℝ W]

theorem fitted_interior (he : ‖e‖ = 1) (hF : Defining F) (ht : 0 < t)
    (hu : t < onSphere F u) : Nonempty (Fitted o u F B t e) := by
  let f := fun z : Plane n => ⟪e,z + e⟫
  let U := {z | 0 < f z} ∩ {z | t < onSphere F (ψ o u z)}
  have ho : IsOpen U := (isOpen_lt continuous_const (show Continuous f by
      unfold f; fun_prop)).inter (isOpen_lt continuous_const
        ((hF.onSphere_smooth (n := n)).continuous.comp (smooth_ψ o u).continuous))
  let g := (Homeomorph.addRight e).toOpenPartialHomeomorph.restrOpen U ho
  have fun_g : (g : Plane n → Plane n) = (· + e) := rfl
  let D : FlatChart e f (levelNormal (B ∘ lift o u) (onSphere F ∘ ψ o u)) :=
    { toOpenPartialHomeomorph := g
      height := fun _ _ => rfl
      smooth := fun _ _ => by rw [fun_g]; fun_prop
      regular := fun z _ => by
        rw [fun_g,fderiv_add_const,fderiv_fun_id]
        exact ⟨.refl ℝ _,rfl⟩
      normal := fun _ hz h => False.elim (hz.2.1.ne' h) }
  refine ⟨⟨f,D,?_,fun z hz => ht.trans hz.2.2,fun z hz => iff_of_true hz.2.1 hz.2.2,
    fun z hz => iff_of_false hz.2.1.ne' hz.2.2.ne'⟩⟩
  exact ⟨mem_univ _,by simp [f,he],by simpa only [mem_ofPred_eq,ψ_zero]⟩

theorem fitted_exists (he : ‖e‖ = 1) (hH : Support H) (hZ : Support Z)
    (hs : SmoothAway H) (hz : SmoothAway Z) (hp : p ∈ Icc (0 : ℝ) 1) (ht : 0 < t)
    (hg : ∀ v, onSphere (Z-H) v = t → GoodLevel o H Z p v)
    (hu : t ≤ onSphere (Z-H) u) :
    Nonempty (Fitted o u (Z-H) (H + p • (Z-H)) t e) := by
  have hF := hH.difference hZ
  rcases hu.eq_or_lt with h | h
  · have h₀ : onSphere (Z-H) (ψ o u 0) = t := by rw [ψ_zero,h]
    have hr := regular_center o u hF (regular_of_good o hH hZ (hg u h.symm))
    have hU : {x | 0 < onSphere (Z-H) (ψ o u x)} ∈ 𝓝 (0 : Plane n) :=
      (isOpen_lt continuous_const (smooth_parameter o u hF
        (hs.difference hz)).continuous).mem_nhds (ht.trans_le h₀.ge)
    obtain ⟨D,hD,hU'⟩ := levelChart_exists o u he hF (hH.segment hZ hp)
      (hs.difference hz) (hs.segment hz p) h₀ hr hU
    exact ⟨⟨_,D,hD,fun _ hx => hU' hx,fun _ _ => sub_pos,fun _ _ => sub_eq_zero⟩⟩
  · exact fitted_interior o u he hF ht h

namespace Fitted

variable {o u} (A : Fitted o u F B t e)

def region : Set (sphere (0 : W) 1) :=
  {v | 0 < ⟪(u : W),(v : W)⟫} ∩ σ o u ⁻¹' A.D.source

theorem open_region : IsOpen A.region := by
  have ho : IsOpen {v : sphere (0 : W) 1 | 0 < ⟪(u : W),(v : W)⟫} :=
    isOpen_lt continuous_const (continuous_const.inner continuous_subtype_val)
  rw [isOpen_iff_mem_nhds]
  exact fun v hv => inter_mem (ho.mem_nhds hv.1)
    ((smooth_σ o u hv.1).continuousAt.preimage_mem_nhds (A.D.open_source.mem_nhds hv.2))

theorem center_mem : u ∈ A.region :=
  ⟨by simpa only [mem_ofPred_eq,ψ_zero] using pole_positive o u 0, by simpa only [mem_preimage,σ_self]
    using A.origin⟩

def param (z : Plane n) : sphere (0 : W) 1 := ψ o u (A.D.symm z)

def read (v : sphere (0 : W) 1) : Plane n :=
  A.D.toOpenPartialHomeomorph (σ o u v)

theorem read_mem {v : sphere (0 : W) 1} (hv : v ∈ A.region) : A.read v ∈ A.D.target :=
  A.D.map_source hv.2

theorem param_mem {z : Plane n} (hz : z ∈ A.D.target) : A.param z ∈ A.region :=
  ⟨pole_positive o u _,by simpa only [param,mem_preimage,σ_ψ] using A.D.map_target hz⟩

theorem param_read {v : sphere (0 : W) 1} (hv : v ∈ A.region) : A.param (A.read v) = v := by
  unfold param read
  rw [A.D.left_inv hv.2,ψ_σ o u hv.1]

theorem read_param {z : Plane n} (hz : z ∈ A.D.target) : A.read (A.param z) = z := by
  unfold read param
  rw [σ_ψ,A.D.right_inv hz]

omit [FiniteDimensional ℝ W] in
theorem side_param {z : Plane n} (hz : z ∈ A.D.target) :
    t < onSphere F (A.param z) ↔ 0 < ⟪e,z⟫ := by
  rw [param,← A.side _ (A.D.map_target hz),A.D.inverse_height hz]

omit [FiniteDimensional ℝ W] in
theorem boundary_param {z : Plane n} (hz : z ∈ A.D.target) :
    onSphere F (A.param z) = t ↔ ⟪e,z⟫ = 0 := by
  rw [param,← A.boundary _ (A.D.map_target hz),A.D.inverse_height hz]

omit [FiniteDimensional ℝ W] in
theorem smooth_param {z : Plane n} (hz : z ∈ A.D.target) :
    ContMDiffAt 𝓘(ℝ, Plane n) (𝓡 (n+1)) ∞ A.param z :=
  (smooth_ψ o u _).comp z (A.D.inverse_smooth hz).contMDiffAt

theorem smooth_read {v : sphere (0 : W) 1} (hv : v ∈ A.region) :
    ContMDiffAt (𝓡 (n+1)) 𝓘(ℝ, Plane n) ∞ A.read v :=
  (A.D.smooth _ hv.2).contMDiffAt.comp v (smooth_σ o u hv.1)

end Fitted

end

end Dar.Forms.Projective.Pole
