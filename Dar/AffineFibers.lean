module

public import Dar.SelectedFaces
public import Dar.SchwarzFiber

@[expose] public section

/-!
# Affine radii of round fibers

A supporting plane that meets each fiber fixes the height of the top
of every centered ball in the direction of its vertical normal.
A common plane direction gives all three radii the same linear part.
The cylindrical description of the overlap fixes its constant term.
-/

open Set Metric ConvexBody
open scoped Pointwise RealInnerProductSpace

namespace Dar.Schwarz
open Competitor

variable {n r : ℕ} {W : Submodule ℝ (E n)}
    {X K L C : ConvexBody (E n)} {f g c : Wᗮ → ℝ}

/-- Every nonempty fiber is the centered ball of the given radius. -/
def HasRoundFibers (W : Submodule ℝ (E n)) (X : ConvexBody (E n)) (f : Wᗮ → ℝ) : Prop :=
  ∀ x : Wᗮ, (fiber W (X : Set (E n)) x).Nonempty →
    fiber W (X : Set (E n)) x = Metric.closedBall (0 : W) (f x)

theorem HasRoundFibers.nonneg (hf : HasRoundFibers W X f) {x : Wᗮ}
    (hx : (fiber W (X : Set (E n)) x).Nonempty) : 0 ≤ f x :=
  Metric.nonempty_closedBall.mp ((hf x hx) ▸ hx : (Metric.closedBall (0 : W) (f x)).Nonempty)

private theorem inner_split (d x : Wᗮ) (e y : W) (t : ℝ) :
    ⟪(x : E n) + y.val, d.val + t • e.val⟫ = ⟪d,x⟫ + t * ⟪y,e⟫ := by
  have h₁ := (Submodule.mem_orthogonal W _).mp d.property _ y.property
  have h₂ := (Submodule.mem_orthogonal W _).mp x.property _ e.property
  rw [real_inner_comm] at h₂
  rw [inner_add_right, real_inner_smul_right, inner_add_left, inner_add_left, h₁,
    h₂, add_zero, zero_add, Submodule.coe_inner, Submodule.coe_inner]
  rw [real_inner_comm]

private theorem support_in_fiber (T : E n →L[ℝ] E r) (hker : W = LinearMap.ker T.toLinearMap)
    {u : U n} (hs : Saturated T X u) {x : Wᗮ} (hx : (fiber W (X : Set (E n)) x).Nonempty) :
    ∃ y ∈ fiber W (X : Set (E n)) x, ⟪(x : E n) + y.val, u.val⟫ = h X u := by
  obtain ⟨v,hv⟩ := hx
  obtain ⟨z,hz,he,hu⟩ := hs ((x : E n) + v.val) hv
  have hv0 : T v.val = 0 := LinearMap.mem_ker.mp (hker.le v.property)
  have hy : z - x.val ∈ W := by
    apply hker.ge
    change T (z - x.val) = 0
    rw [map_sub, he, map_add, hv0, add_zero, sub_self]
  refine ⟨⟨z - x.val, hy⟩, ?_, ?_⟩
  · change x.val + (z - x.val) ∈ X
    rwa [add_sub_cancel]
  · simpa using hu

/-- The radius at x is determined by the support value and the
horizontal component d of the normal. -/
theorem HasRoundFibers.affine (hf : HasRoundFibers W X f)
    (T : E n →L[ℝ] E r) (hker : W = LinearMap.ker T.toLinearMap)
    {u : U n} (hs : Saturated T X u) {e : W} (he : ‖e‖ = 1)
    {d : Wᗮ} {t : ℝ} (ht : 0 < t) (hu : u.val = d.val + t • e.val)
    (x : Wᗮ) (hx : (fiber W (X : Set (E n)) x).Nonempty) :
    f x = h X u / t + ⟪(-t⁻¹) • d,x⟫ := by
  have htop : f x • e ∈ fiber W (X : Set (E n)) x := by
    rw [hf x hx,mem_closedBall_zero_iff,norm_smul,he,mul_one,
      Real.norm_of_nonneg (hf.nonneg hx)]
  have hlo := inner_le_innerSupportFun u.val (show x.val + (f x • e).val ∈ X from htop)
  change ⟪x.val + (f x • e).val,u.val⟫ ≤ h X u at hlo
  have hinner : ⟪f x • e,e⟫ = f x := by
    rw [Submodule.coe_inner, Submodule.coe_smul, real_inner_smul_left,
      real_inner_self_eq_norm_sq, show ‖e.val‖ = 1 from he, one_pow, mul_one]
  rw [hu,inner_split,hinner] at hlo
  obtain ⟨y,hy,hyu⟩ := support_in_fiber T hker hs hx
  rw [hf x hx,mem_closedBall_zero_iff] at hy
  rw [hu,inner_split] at hyu
  have hle : ⟪y,e⟫ ≤ f x := (real_inner_le_norm _ _).trans (by rwa [he,mul_one])
  have hupp : h X u ≤ ⟪d,x⟫ + t * f x :=
    hyu.ge.trans (add_le_add_right (mul_le_mul_of_nonneg_left hle ht.le) _)
  have hlin : ⟪(-t⁻¹) • d,x⟫ = (-t⁻¹) * ⟪d,x⟫ := by
    rw [Submodule.coe_inner, Submodule.coe_inner, Submodule.coe_smul,real_inner_smul_left]
  rw [hlin, ← le_antisymm hlo hupp]
  field_simp
  ring


/-- The constant term for the overlap is that of L. Indeed, the top of
the central fiber of L belongs to the cylinder over K. -/
theorem affine_fibers (T : E n →L[ℝ] E r) (hker : W = LinearMap.ker T.toLinearMap)
    (hdim : 0 < Module.finrank ℝ W)
    (hf : HasRoundFibers W K f) (hg : HasRoundFibers W L g) (hc : HasRoundFibers W C c)
    (hCL : (C : Set (E n)) = (L : Set (E n)) ∩ T ⁻¹' (T '' (K : Set (E n))))
    (hCK : C ≤ K) (h0 : (0 : E n) ∈ interior (C : Set (E n)))
    (hs : ∀ e : E n, e ∈ W → ‖e‖ = 1 → ∃ u : U n, ∃ t : ℝ,
      0 < t ∧ u.val - t • e ∈ Wᗮ ∧ Saturated T K u ∧ Saturated T L u ∧ Saturated T C u) :
    ∃ (ℓ : Wᗮ) (a b : ℝ), b ≤ a ∧ 0 < b ∧
      (∀ x, (fiber W (K : Set (E n)) x).Nonempty → f x = a + ⟪ℓ,x⟫) ∧
      (∀ x, (fiber W (L : Set (E n)) x).Nonempty → g x = b + ⟪ℓ,x⟫) ∧
      (∀ x, (fiber W (C : Set (E n)) x).Nonempty → c x = b + ⟪ℓ,x⟫) := by
  let : Nontrivial W := Module.finrank_pos_iff.mp hdim
  obtain ⟨e,he⟩ := (NormedSpace.sphere_nonempty (x := (0 : W))).mpr zero_le_one
  have hn : ‖e‖ = 1 := mem_sphere_zero_iff_norm.mp he
  obtain ⟨u,t,ht,hd,hK,hL,hC⟩ := hs e.val e.property hn
  let d : Wᗮ := ⟨u.val - t • e.val, hd⟩
  have hu : u.val = d.val + t • e.val := (sub_add_cancel _ _).symm
  have hsub : (C : Set (E n)) ⊆ L := hCL.subset.trans inter_subset_left
  have hc0 := interior_subset h0
  have hb : h C u = h L u := by
    apply le_antisymm (innerSupportFun_le_iff.mpr fun _ hx => inner_le_innerSupportFun _ (hsub hx))
    obtain ⟨y,hy,hyT,hyu⟩ := hL 0 (hsub hc0)
    have hyC : y ∈ C := hCL.symm.subset ⟨hy,0,hCK hc0,hyT.symm⟩
    exact hyu.ge.trans (inner_le_innerSupportFun _ hyC)
  have ha : h C u ≤ h K u :=
    le_iff_forall_innerSupportFun_sphere_le.mp hCK u
  have hpos : 0 < h C u := (innerSupportFun_pos_iff h0).mpr (ne_zero_of_mem_unit_sphere u)
  refine ⟨(-t⁻¹) • d,h K u / t,h C u / t,div_le_div_of_nonneg_right ha ht.le,
    div_pos hpos ht,hf.affine T hker hK hn ht hu,?_,hc.affine T hker hC hn ht hu⟩
  rw [hb]
  exact hg.affine T hker hL hn ht hu

end Dar.Schwarz
