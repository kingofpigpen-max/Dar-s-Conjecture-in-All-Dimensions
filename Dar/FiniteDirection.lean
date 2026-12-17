module

public import Dar.SmallCap
public import Dar.CapDirection

@[expose] public section

/-!
# Uniform separation estimates before passage to a limit

For bounded mass ratios one can use a point in each of the two caps
and the shift of their complementary pieces. Above a larger threshold
the cutting section of the intersection alone suffices.
-/

open MeasureTheory Set Filter Topology ConvexBody Metric
open scoped Pointwise RealInnerProductSpace

namespace Dar.Configuration
open Competitor Cut

variable {j r : ℕ} {w : ℝ} (F : Configuration w j r) {u : U (j+1)} {p : Ioo (0 : ℝ) 1}

noncomputable def moment (u : U (j+1)) (p : Ioo (0 : ℝ) 1) :=
  V ⟨0,F.contacts.inside⟩ F.μ u p

noncomputable def dir (u : U (j+1)) (p : Ioo (0 : ℝ) 1) :=
  (mass F.μ (cutPiece F.selected.position u p))⁻¹ • F.moment u p

theorem mass_pos (A : CutPiece F.selected.position u p) (hu : u.val ∈ F.S) :
    0 < mass F.μ A :=
  (norm_pos_iff.mpr (F.nonzero u hu p)).trans_le
    (norm_V_le_mass (Nat.succ_pos _) F.contacts A)

theorem norm_dir (hu : u.val ∈ F.S) (p : Ioo (0 : ℝ) 1) : ‖F.dir u p‖ ≤ 1 := by
  let A := cutPiece F.selected.position u p
  have hp := F.mass_pos A hu
  rw [dir, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_le_iff₀ hp,mul_one]
  exact norm_V_le_mass (Nat.succ_pos _) F.contacts A

theorem support_min :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ v, 4*ρ ≤ h F.C v := by
  obtain ⟨v,hv⟩ := (NormedSpace.sphere_nonempty (x := (0 : E (j+1)))).mpr zero_le_one
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMinOn (f := h F.C) ⟨⟨v,hv⟩,mem_univ _⟩
    (Convex.continuous_innerSupportFun_sphere F.C).continuousOn
  have hp : 0 < h F.C x := (innerSupportFun_pos_iff F.contacts.inside).mpr
    (ne_zero_of_mem_unit_sphere x)
  exact ⟨h F.C x / 4,by positivity,fun y => by
    rw [mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)]; exact hx (mem_univ y)⟩

variable {ρ γ : ℝ} {a c : E (j+1)}

theorem dir_bounds (A : CutPiece F.selected.position u p)
    (hu : u.val ∈ F.S) (hr : ∀ v, 4*ρ ≤ h F.C v) (ha : ‖a‖ ≤ ρ)
    (hc : c ∈ F.C) (he : ⟪c,u.val⟫ = capHeight ⟨0,F.contacts.inside⟩ u p) :
    3*ρ - ((j+1:ℕ):ℝ)*p.val / mass F.μ A ≤ ⟪F.dir u p,c-a⟫ ∧
      ∀ x ∈ F.K, ⟪F.dir u p,x-c⟫ ≤ ((j+1:ℕ):ℝ)*p.val / mass F.μ A := by
  have hb := cap_support_bounds (Nat.le_succ_of_le F.dim) F.contacts A hr hc he
  have hq := F.mass_pos A hu
  have h (d : E (j+1)) : ⟪F.dir u p,d⟫ = ⟪d,F.moment u p⟫ / mass F.μ A := by
    rw [dir,real_inner_smul_left,real_inner_comm,div_eq_inv_mul]
    rfl
  constructor
  · have hs : ⟪F.dir u p,a⟫ ≤ ρ := (real_inner_le_norm _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (F.norm_dir hu p)).trans ha)
    rw [inner_sub_right,h]
    have hl : 4*ρ - ((j+1:ℕ):ℝ)*p.val / mass F.μ A ≤ ⟪c,F.moment u p⟫ / mass F.μ A := by
      rw [sub_le_iff_le_add, ← add_div,le_div_iff₀ hq]
      exact (hb.mass_le.trans hb.upper).trans_eq (add_comm _ _)
    linarith only [hs,hl]
  intro x hx
  rw [h,inner_sub_left,div_le_div_iff_of_pos_right hq,sub_le_iff_le_add]
  exact (F.K.inner_le_innerSupportFun _ hx).trans (hb.left.trans hb.upper)

private theorem choose_shift (A : CutPiece F.selected.position u p)
    (B : CutPiece F.selected.position (-u) (other p)) (hu : u.val ∈ F.S) :
    ∃ x ∈ A.X, ∃ y ∈ A.Y, ⟪F.dir u p,x-y-B.z⟫ ≤ 0 := by
  obtain ⟨x,hx⟩ := A.Z.nonempty
  change x ∈ (A.Z : Set (E (j+1))) at hx
  rw [A.inter] at hx
  obtain ⟨hx,y,hy,hy'⟩ := hx
  refine ⟨x,hx,y,hy,?_⟩
  rw [sub_eq_of_eq_add hy'.symm, dir,real_inner_smul_left]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (F.mass_pos A hu).le)
    (neg_nonneg.mp (capError_nonneg (Nat.le_succ_of_le F.dim) F.lower F.upper
      F.selected.minimum F.contacts F.contacts.symm A B))

/-- A single estimate applies to both bounded and intermediate mass ratios.
The radius of the allowed change of origin is independent of the level. -/
theorem shift_estimate (hr : 0 < ρ) (hl : ∀ v, 4*ρ ≤ h F.C v) :
    ∃ b g : ℝ, 0 < b ∧ 0 < g ∧ ∀ (u : U (j+1)) (p : Ioo (0 : ℝ) 1),
    u.val ∈ F.S → p.val ≤ b → ∀ γ : ℝ, 0 < γ → γ ≤ g →
    ∀ a : E (j+1), ‖a‖ ≤ ρ → ∀ c ∈ F.C, ⟪c,u.val⟫ = capHeight ⟨0,F.contacts.inside⟩ u p →
    ∀ (A : CutPiece F.selected.position u p) (B : CutPiece F.selected.position (-u) (other p)),
      ∃ x ∈ A.X, ∃ y ∈ A.Y, ⟪F.dir u p,x-y-B.z-γ • (c-a)⟫ ≤ -(γ*ρ) := by
  let D := ((j+1:ℕ):ℝ)/ρ
  have hD : 0 < D := by unfold D; positivity
  obtain ⟨b,hb,h⟩ := F.small_cap hD.le
  obtain ⟨R,hR,hcR⟩ := F.C.isCompact.isBounded.exists_pos_norm_le
  refine ⟨b,b/D/(R+2*ρ),hb,by positivity,?_⟩
  intro u p hu hp γ hγ hg a ha c hc he A B
  have hq := F.mass_pos A hu
  by_cases hsmall : mass F.μ A ≤ D*p.val
  · obtain ⟨x,hx,y,hy,ht⟩ := h u p hu hp A B hsmall
    have hd : ⟪F.dir u p,x-y-B.z⟫ ≤ -(b/D) := by
      rw [dir,real_inner_smul_left]
      apply (inv_mul_le_iff₀ hq).mpr
      refine ht.le.trans ?_
      rw [mul_neg,neg_le_neg_iff,← mul_div_assoc,div_le_iff₀ hD]
      exact (mul_le_mul_of_nonneg_right hsmall hb.le).trans_eq (by ring)
    have hca : -(R+ρ) ≤ ⟪F.dir u p,c-a⟫ := by
      apply (abs_le.mp _).1
      exact (abs_real_inner_le_norm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
        (F.norm_dir hu p)).trans ((norm_sub_le _ _).trans (add_le_add (hcR c hc) ha)))
    refine ⟨x,hx,y,hy,?_⟩
    rw [inner_sub_right,real_inner_smul_right]
    have hv := (le_div_iff₀ (by positivity : 0 < R+2*ρ)).mp hg
    linarith only [hd,hv,mul_le_mul_of_nonneg_left hca hγ.le]
  obtain ⟨x,hx,y,hy,ht⟩ := F.choose_shift A B hu
  have hu' := (F.dir_bounds A hu hl ha hc he).1
  have hd : ((j+1:ℕ):ℝ)*p.val / mass F.μ A ≤ ρ := by
    rw [div_le_iff₀ hq,mul_comm ρ,← div_le_iff₀ hr,mul_div_right_comm]
    exact le_of_not_ge hsmall
  refine ⟨x,hx,y,hy,?_⟩
  rw [inner_sub_right,real_inner_smul_right]
  have hv : ρ ≤ ⟪F.dir u p,c-a⟫ := by linarith
  linarith only [ht,mul_le_mul_of_nonneg_left hv hγ.le]

theorem large_mass (A : CutPiece F.selected.position u p)
    (hu : u.val ∈ F.S) (hr : 0 < ρ) (hl : ∀ v, 4*ρ ≤ h F.C v)
    (ha : ‖a‖ ≤ ρ) (hc : c ∈ F.C) (he : ⟪c,u.val⟫ = capHeight ⟨0,F.contacts.inside⟩ u p)
    (hγ : 0 < γ) (hg : γ ≤ 1)
    (hq : ((j+1:ℕ):ℝ)/(γ*ρ)*p.val ≤ mass F.μ A) :
    ∀ x ∈ F.K, ⟪F.dir u p,x-c-γ • (c-a)⟫ ≤ -(γ*ρ) := by
  have hd : ((j+1:ℕ):ℝ)*p.val / mass F.μ A ≤ γ*ρ := by
    rw [div_le_iff₀ (F.mass_pos A hu),mul_comm (γ*ρ),
      ← div_le_iff₀ (mul_pos hγ hr),mul_div_right_comm]
    exact hq
  obtain ⟨h₁,h₂⟩ := F.dir_bounds A hu hl ha hc he
  intro x hx
  have hv : 2*ρ ≤ ⟪F.dir u p,c-a⟫ := by linarith [mul_le_of_le_one_left hr.le hg]
  rw [inner_sub_right,real_inner_smul_right]
  linarith only [hd,h₂ x hx,mul_le_mul_of_nonneg_left hv hγ.le]

end Dar.Configuration
