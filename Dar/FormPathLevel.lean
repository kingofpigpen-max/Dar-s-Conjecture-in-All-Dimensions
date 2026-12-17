module

public import Dar.FormDeformation
public import Dar.FormSmallLevel

@[expose] public section

/-!
# A common regular collar for the entire path

At each zero of the defining function, use the affine chart centred
there. The strict quadratic inequality persists for nearby points
and parameters. Compactness of the parameter interval times the
sphere gives one threshold, independent of the form and of the
support function on the path.
-/

open TauCeti Module Metric Bundle Filter Set
open scoped Manifold ContDiff RealInnerProductSpace Topology

namespace Dar.Forms.Projective.Pole

noncomputable section

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {n : ℕ} [Fact (finrank ℝ W = n+1+1)] (o : Orientation ℝ W (Fin (n+1+1)))
  {H Z : W → ℝ}

def GoodLevel (H Z : W → ℝ) (p : ℝ) (v : sphere (0 : W) 1) : Prop :=
  ∃ u : sphere (0 : W) 1, 0 < ⟪(u : W),(v : W)⟫ ∧
    fderiv ℝ (onSphere (Z-H) ∘ ψ o u) (σ o u v) ≠ 0 ∧ ∀ w : Plane n,
      0 ≤ shapeValue ((Z-H) ∘ lift o u) ((H + p • (Z-H)) ∘ lift o u)
        (onSphere (Z-H) ∘ ψ o u) (σ o u v) w

theorem good_near (hH : Support H) (hZ : Support Z) {u : sphere (0 : W) 1}
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hu : onSphere (Z-H) u = 0)
    (hr : mfderiv (𝓡 (n+1)) 𝓘(ℝ, ℝ) (onSphere (Z-H)) u ≠ 0) :
    ∀ᶠ q : ℝ × sphere (0 : W) 1 in 𝓝 (p,u), GoodLevel o H Z q.1 q.2 := by
  have hd := hH.difference hZ
  have he : (Z-H) ∘ lift o u = radius o u * (onSphere (Z-H) ∘ ψ o u) :=
    funext (lift_homogeneous o u hd.homogeneous)
  have hF : ContDiffAt ℝ 1 ((Z-H) ∘ lift o u) 0 :=
    ((hd.smooth _ (lift_ne o u 0)).of_le (by norm_num)).comp _
      ((lift_smooth o u).contDiffAt.of_le (by norm_num))
  have hf : ContDiffAt ℝ 2 (onSphere (Z-H) ∘ ψ o u) 0 :=
    contMDiffAt_iff_contDiffAt.mp ((hd.onSphere_smooth (ψ o u 0)).comp _
      ((ψ_smooth o u 0).of_le (by norm_num)))
  have hs := regular_shape_near (p := (p,0)) he
    ((radius_smooth o u).differentiable (by simp) 0) (radius_pos o u 0) hF hf
    (joint o u hH hZ (p,0)) (lift_pos o u (hH.segment hZ hp) 0)
    (by simpa only [Function.comp_apply,ψ_zero] using hu) (regular_center o u hd hr)
  have hh : 0 < ⟪(u : W),(u : W)⟫ := by
    rw [real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere,one_pow]
    norm_num
  have ho : IsOpen {v : sphere (0 : W) 1 | 0 < ⟪(u : W),(v : W)⟫} :=
    isOpen_lt continuous_const (continuous_const.inner continuous_subtype_val)
  have hσ : ContinuousAt (fun q : ℝ × sphere (0 : W) 1 => (q.1,σ o u q.2)) (p,u) :=
    continuousAt_fst.prodMk ((σ_smooth o u hh).continuousAt.comp (f := Prod.snd) (x := (p,u))
      continuousAt_snd)
  have ht : Tendsto (fun q : ℝ × sphere (0 : W) 1 => (q.1,σ o u q.2)) (𝓝 (p,u)) (𝓝 (p,0)) := by
    simpa only [σ_self] using hσ.tendsto
  filter_upwards [ht.eventually hs,(continuousAt_snd (p := (p,u))).eventually
    (ho.eventually_mem (x := u) hh)] with q hq hv using ⟨u,hv,hq⟩

theorem good_levels (hH : Support H) (hZ : Support Z)
    (hr : ∀ u, onSphere (Z-H) u = 0 → mfderiv (𝓡 (n+1)) 𝓘(ℝ, ℝ) (onSphere (Z-H)) u ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ p ∈ Icc (0 : ℝ) 1, ∀ v, onSphere (Z-H) v = t → GoodLevel o H Z p v := by
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ (univ : Set (sphere (0 : W) 1))) :=
    isCompact_Icc.prod isCompact_univ
  suffices h : ∀ᶠ t : ℝ in 𝓝 0, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set (sphere (0 : W) 1)),
      onSphere (Z-H) q.2 = t → GoodLevel o H Z q.1 q.2 by
    exact h.mono fun t ht p hp v => ht (p,v) ⟨hp,mem_univ v⟩
  apply hK.eventually_forall_of_forall_eventually
  intro q hq
  by_cases he : onSphere (Z-H) q.2 = 0
  · have hs := good_near o hH hZ hq.1 he (hr _ he)
    filter_upwards [(continuousAt_snd (p := ((0 : ℝ),q))).eventually hs] with s h
    exact fun _ => h
  have hd : ContinuousAt (fun z : ℝ × (ℝ × sphere (0 : W) 1) =>
      onSphere (Z-H) z.2.2 - z.1) (0,q) :=
    (((hH.difference hZ).onSphere_smooth (n := n)).continuous.continuousAt.comp
      (f := fun z : ℝ × (ℝ × sphere (0 : W) 1) => z.2.2)
      (x := ((0 : ℝ),q)) (by fun_prop)).sub continuousAt_fst
  filter_upwards [hd.eventually_ne (y := 0) (by simpa using he)] with z hz
  exact fun h => (hz (sub_eq_zero.mpr h)).elim

end

end Dar.Forms.Projective.Pole
