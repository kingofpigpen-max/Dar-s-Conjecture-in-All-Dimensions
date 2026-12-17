module

public import Dar.FiniteDirection
public import Dar.MaximumSet

@[expose] public section

/-!
# Limits of points on moving caps

The normalization used in the degree calculation can only strengthen
the lower bound on the scalar product. All extractions below are in
compact sets independent of the volume fraction.
-/

open MeasureTheory Set Filter Topology ConvexBody Metric
open scoped Pointwise RealInnerProductSpace

namespace Dar
open Competitor Cut

variable {n j r : ℕ} {w : ℝ} {X : ConvexBody (E n)}
    {u : U n} {v : ℕ → U n} {p : ℕ → Ioo (0 : ℝ) 1}

/-- The exposed face in ambient coordinates. -/
def exposed (X : ConvexBody (E n)) (u : U n) : Set (E n) :=
  {x | x ∈ X ∧ ⟪x,u.val⟫ = h X u}

theorem limit_exposed (hX : (interior (X : Set (E n))).Nonempty)
    (hu : Tendsto v atTop (𝓝 u)) (hp : Tendsto (fun i => (p i).val) atTop (𝓝 0))
    {x : ℕ → E n} {z : E n} (hx : ∀ i, x i ∈ capBody hX (v i) (p i))
    (hz : Tendsto x atTop (𝓝 z)) : z ∈ exposed X u := by
  have hmem := X.isCompact.isClosed.mem_of_tendsto hz
    (Eventually.of_forall fun i => (hx i).1)
  refine ⟨hmem,le_antisymm (X.inner_le_innerSupportFun _ hmem) ?_⟩
  exact le_of_tendsto_of_tendsto (tendsto_capHeight_zero hX hu hp)
    (hz.inner ((continuous_subtype_val.tendsto _).comp hu))
    (Eventually.of_forall fun i => (hx i).2)

theorem cluster_section (hX : (interior (X : Set (E n))).Nonempty)
    (hu : Tendsto v atTop (𝓝 u)) (hp : Tendsto (fun i => (p i).val) atTop (𝓝 0)) :
    ∃ (c : E n) (d : ℕ → E n) (φ : ℕ → ℕ), c ∈ exposed X u ∧ StrictMono φ ∧
      Tendsto d atTop (𝓝 c) ∧ ∀ i, d i ∈ X ∧
        ⟪d i,(v (φ i)).val⟫ = capHeight hX (v (φ i)) (p (φ i)) := by
  choose d hd he using fun i => section_point hX (v i) (p i)
  obtain ⟨c,_,φ,hφ,ht⟩ := X.isCompact.tendsto_subseq hd
  exact ⟨c,d ∘ φ,φ,limit_exposed (p := p ∘ φ) hX (hu.comp hφ.tendsto_atTop)
    (hp.comp hφ.tendsto_atTop) (fun i => ⟨hd (φ i),(he (φ i)).ge⟩) ht,
    hφ,ht,fun i => ⟨hd (φ i),he (φ i)⟩⟩

variable {K L C : ConvexBody (E n)} {P : Bodies n} {pos : Position P K L C}

theorem cluster_pieces (hu : Tendsto v atTop (𝓝 u)) (hp : Tendsto (fun i => (p i).val) atTop (𝓝 0))
    (A : ∀ i, CutPiece pos (v i) (p i))
    (B : ∀ i, CutPiece pos (-(v i)) (other (p i)))
    {x y : ℕ → E n} (hx : ∀ i, x i ∈ (A i).X) (hy : ∀ i, y i ∈ (A i).Y) :
    ∃ (a b z : E n) (φ : ℕ → ℕ), a ∈ exposed K u ∧ b ∈ exposed L u ∧ StrictMono φ ∧
      Tendsto (x ∘ φ) atTop (𝓝 a) ∧ Tendsto (y ∘ φ) atTop (𝓝 b) ∧
      z ∈ maxSet K L ∧ Tendsto (fun i => (B (φ i)).z) atTop (𝓝 z) := by
  simp_rw [CutPiece.left] at hx
  simp_rw [CutPiece.right] at hy
  obtain ⟨z,ψ,hψ,hz,hz'⟩ := lower_subseq B hp
  obtain ⟨⟨a,b⟩,_,θ,hθ,ht⟩ := (K.isCompact.prod L.isCompact).tendsto_subseq
    (x := fun i => (x (ψ i),y (ψ i))) (fun i => ⟨(hx (ψ i)).1,(hy (ψ i)).1⟩)
  let φ := ψ ∘ θ
  have hφ : StrictMono φ := hψ.comp hθ
  rw [nhds_prod_eq] at ht
  have ha : Tendsto (x ∘ φ) atTop (𝓝 a) := ht.fst
  have hb : Tendsto (y ∘ φ) atTop (𝓝 b) := ht.snd
  exact ⟨a,b,z,φ,limit_exposed (p := p ∘ φ) pos.left_nonempty (hu.comp hφ.tendsto_atTop)
    (hp.comp hφ.tendsto_atTop) (fun i => hx (φ i)) ha,
    limit_exposed (p := p ∘ φ) pos.right_nonempty (hu.comp hφ.tendsto_atTop)
    (hp.comp hφ.tendsto_atTop) (fun i => hy (φ i)) hb,hφ,ha,hb,hz',hz.comp hθ.tendsto_atTop⟩

namespace Configuration

variable (F : Configuration w j r)

theorem G_estimate {u : sphere (0 : F.S) 1} {p : Ioo (0 : ℝ) 1} {b : ℝ} {d : E (j+1)}
    (hb : 0 < b) (hd : ⟪F.dir (capDirection u) p,d⟫ ≤ -b) :
    b ≤ ⟪(F.G p u).val.val,d⟫ := by
  have hu : (capDirection u).val ∈ F.S := u.val.property
  have he : (F.G p u).val.val = -NormedSpace.normalize (F.dir (capDirection u) p) := by
    rw [dir, NormedSpace.normalize_smul_of_pos (inv_pos.mpr (F.mass_pos _ hu))]
    rfl
  let D := F.dir (capDirection u) p
  have hc : b ≤ ‖D‖ * ⟪(F.G p u).val.val,d⟫ := by
    rw [he,inner_neg_left,mul_neg,← real_inner_smul_left,NormedSpace.norm_smul_normalize]
    exact le_neg.mpr hd
  have hp : 0 ≤ ⟪(F.G p u).val.val,d⟫ := by
    by_contra! hh
    exact hb.not_ge (hc.trans (mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) hh.le))
  exact hc.trans (mul_le_of_le_one_left hp (F.norm_dir hu p))

end Configuration
end Dar
