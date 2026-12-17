module

public import Dar.Stability
public import Dar.Model
public import PaperLib.Geometry.Convex.MixedVolume.AleksandrovFenchelBase
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

/-!
# From Aleksandrov–Fenchel to the mixed volume bound in Corollary 1.6

Permute the two varying slots to the head of the tuple. The remaining
slots have the same entries in three successive coefficients. The exact
last coefficient in the volume polynomial is retained in the upper bound.
-/

open MeasureTheory Set ConvexBody
open scoped Pointwise

namespace Dar.Mixed

local notation "E" n:max => EuclideanSpace ℝ (Fin n)
variable {n : ℕ} (X Y : ConvexBody (E n))

noncomputable def v (i : ℕ) := Convex.mixedVolumePair i (Y : Set (E n)) (X : Set (E n))

private def tuple (k : ℕ) (j : Fin n) := if j.val < k then Y else X

private theorem permute (i : ℕ) (σ : Equiv.Perm (Fin n)) :
    mixedVolume (tuple X Y i ∘ σ) = v X Y i := by
  rw [mixedVolume_comp_perm, mixedVolume_eq_convex_mixedVolume, v, Convex.mixedVolumePair_def]
  simp only [tuple, apply_ite SetLike.coe]

theorem adjacent (i : ℕ) (hi : i+2 ≤ n) : v X Y i * v X Y (i+2) ≤ v X Y (i+1) ^ 2 := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let s : Fin n := ⟨i, by omega⟩
  let t : Fin n := ⟨i+1, by omega⟩
  let σ := (Equiv.swap b t).trans (Equiv.swap a s)
  have h₀ : σ a = s := by
    change Equiv.swap a s (Equiv.swap b t a) = s
    rw [Equiv.swap_apply_of_ne_of_ne (show a ≠ b by simp [a,b])
      (show a ≠ t by simp [a,t]), Equiv.swap_apply_left]
  have h₁ : σ b = t := by
    change Equiv.swap a s (Equiv.swap b t b) = t
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (show t ≠ a by simp [t,a])
      (show t ≠ s by simp [t,s])]
  let Z := tuple X Y i ∘ σ
  have upd (k : ℕ) (hl : i ≤ k) (hu : k ≤ i+2) :
      Function.update (Function.update Z a (tuple X Y k s)) b (tuple X Y k t) =
        tuple X Y k ∘ σ := by
    funext j
    by_cases hb : j = b
    · simp [hb, h₁]
    rw [Function.update_of_ne hb]
    by_cases ha : j = a
    · simp [ha,h₀]
    rw [Function.update_of_ne ha]
    have hs : (σ j).val ≠ i := fun he => ha (σ.injective ((Fin.ext he : σ j = s).trans h₀.symm))
    have ht : (σ j).val ≠ i+1 := fun he => hb (σ.injective ((Fin.ext he : σ j = t).trans h₁.symm))
    simp only [Z, Function.comp_apply, tuple]
    split_ifs <;> first | rfl | omega
  have h := mixedVolume_update_sq_ge_mul (show 2 ≤ n by omega) Y X Z
  have hX := upd i le_rfl (by omega)
  have hY := upd (i+2) (by omega) le_rfl
  have hM := upd (i+1) (by omega) (by omega)
  simp [tuple, s, t] at hX hY hM
  rw [mul_comm, ← permute X Y i σ, ← permute X Y (i+2) σ, ← permute X Y (i+1) σ,
    ← hY, ← hX, ← hM]
  exact h

theorem upper (hn : 0 < n) (hx : (interior (X : Set (E n))).Nonempty)
    (hy : (interior (Y : Set (E n))).Nonempty)
    (ha : volume.real (X : Set (E n)) = 1) (hb : volume.real (Y : Set (E n)) = 1) :
    1 ≤ v X Y 1 ∧ volume.real (↑(X + Y) : Set (E n)) ≤
      (1 + v X Y 1) ^ n - v X Y 1 ^ n + 1 := by
  have h₀ : v X Y 0 = 1 := (Convex.mixedVolumePair_zero Y X).trans ha
  have hₙ : v X Y n = 1 := by
    rw [v, Convex.mixedVolumePair_comm le_rfl, Nat.sub_self, Convex.mixedVolumePair_zero, hb]
  have hv (i : ℕ) (_ : i ≤ n) : 0 < v X Y i := by
    rw [← permute X Y i (Equiv.refl _)]
    apply mixedVolume_pos_of_nonempty_interior
    intro u
    simp only [Function.comp_apply, tuple]
    split <;> assumption
  have hvol := Convex.volumeReal_smul_add_smul_eq_sum_choose_mul_mixedVolumePair Y X
    (show (0:ℝ) ≤ 1 by norm_num) (show (0:ℝ) ≤ 1 by norm_num)
  simp only [one_smul, one_pow, mul_one, add_comm Y X] at hvol
  let D := volume.real (↑(X+Y) : Set (E n)) ^ (n:ℝ)⁻¹
  have hD : D ^ n = volume.real (↑(X+Y) : Set (E n)) :=
    Real.rpow_inv_natCast_pow measureReal_nonneg hn.ne'
  rw [← hD]
  apply mixed_volume_bounds hn h₀ hₙ hv (adjacent X Y)
  rw [hD, hvol]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

end Dar.Mixed
