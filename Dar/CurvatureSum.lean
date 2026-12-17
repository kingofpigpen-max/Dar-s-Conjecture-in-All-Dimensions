module

public import Dar.CurvatureHull

@[expose] public section

/-!
# The curvature bound at a sum of two barycenters

The two supporting faces have the same normal. Tangential
displacements can be shared between the two faces or assigned
entirely to either one.
-/

open MeasureTheory Set ConvexBody
open scoped Pointwise RealInnerProductSpace

namespace Dar.Boundary
open Competitor

variable {n k : ℕ} {K L Y : ConvexBody (E n)} {u : U n} {x y : E n} {s t σ : ℝ}

variable {F G : CurvatureOp n k}

theorem costs_pos (hf : (x,F) ∈ costs K u k) :
    GeometricMean.Positive (fun v => ⟪F v,v⟫) := by
  obtain ⟨M,hm,_,h⟩ := hf
  exact ⟨fun v => ((Wedge.positive hm k).inner_nonneg_left v).trans (h v),by simp⟩

theorem costs_add (hf : (x,F) ∈ costs K u k) (hg : (y,G) ∈ costs L u k)
    {w : ℝ} (hw : w ∈ Ioo (0 : ℝ) 1) :
    ∃ M : E n →ₗ[ℝ] E n, M.IsPositive ∧ ArcCost (K+L) u (x+y) M ∧
      ∀ v, Wedge.value k M v ≤ (Perturbed.c w)^k *
        GeometricMean.mean (1-w) (fun z => ⟪F z,z⟫) (fun z => ⟪G z,z⟫) v := by
  have hf' := costs_pos hf
  have hg' := costs_pos hg
  obtain ⟨A,hA,hx,ha⟩ := hf
  obtain ⟨B,hB,hy,hb⟩ := hg
  obtain ⟨M,hM,ha',hd⟩ := Wedge.sum hA hB
  have hadd : ArcCost (K+L) u (x+y) M := hx.add hy
    (by simpa only [Wedge.Attained,one_smul,one_mul] using ha')
  refine ⟨M,hM,hadd,fun v => (hd _ hw k v).trans ?_⟩
  have hp : 1-w ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hw.2,sub_lt_self 1 hw.1⟩
  have hc : 0 ≤ Perturbed.c w := mul_nonneg (Real.rpow_nonneg hw.1.le _)
    (Real.rpow_nonneg hp.1.le _)
  exact mul_le_mul_of_nonneg_left (GeometricMean.mono hp
    (GeometricMean.positive_form (Wedge.positive hA k))
    (GeometricMean.positive_form (Wedge.positive hB k)) hf' hg' ha hb v) (pow_nonneg hc _)

theorem costs_translate (hf : (x,F) ∈ costs K u k) (hy : y ∈ L) :
    (x+y,F) ∈ costs (K+L) u k := by
  obtain ⟨M,hM,hx,h⟩ := hf
  refine ⟨M,hM,?_,h⟩
  intro v δ hδ
  filter_upwards [hx v δ hδ] with τ hτ
  change _ ∈ (↑(K + L) : Set (E n))
  rw [coe_add]
  exact ⟨_,hτ,y,hy,by simp only [testArc]; abel⟩

theorem curvature_sum (hs : 0 < σ) (hu : (u,x+y+σ • u.val) ∈
    bundle (K+L+σ • unitBall n)) (hd : DifferentiableAt ℝ (gauss (K+L)) (x+y+σ • u.val))
    (hx : x ∈ K) (hy : y ∈ L) (hf : (x,F) ∈ costs K u k) (hg : (y,G) ∈ costs L u k)
    {w : ℝ} (hw : w ∈ Ioo (0 : ℝ) 1) (v : Blade n k) :
    let q := ⟪curvature (K+L) k (x+y+σ • u.val) v,v⟫
    q ≤ ⟪F v,v⟫ ∧ q ≤ ⟪G v,v⟫ ∧ q ≤ (Perturbed.c w)^k *
      GeometricMean.mean (1-w) (fun z => ⟪F z,z⟫) (fun z => ⟪G z,z⟫) v := by
  have he {H : CurvatureOp n k} (hh : (x+y,H) ∈ costs (K+L) u k) :
      ⟪curvature (K+L) k (x+y+σ • u.val) v,v⟫ ≤ ⟪H v,v⟫ := by
    obtain ⟨M,hM,hm,h⟩ := hh
    exact curvature_le hs hu hd ⟨M,hM,hm.shift hs.le,h⟩ v
  have hi := costs_translate hg hx
  rw [add_comm y,add_comm L] at hi
  refine ⟨he (costs_translate hf hy),he hi,?_⟩
  obtain ⟨M,hM,hm,h⟩ := costs_add hf hg hw
  have h₀ : 0 < coreDist (K+L) (x+y+σ • u.val) := by rw [coreDist_eq hs.le hu]; exact hs
  exact (Wedge.mono (shape_positive h₀ hd).toLinearMap hM
    ((hm.shift hs.le).shape_le hs hu hd) v).trans (h v)

end Dar.Boundary
