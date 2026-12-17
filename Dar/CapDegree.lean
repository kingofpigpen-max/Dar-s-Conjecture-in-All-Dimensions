module

public import Dar.CapMap
public import PaperLib.AlgebraicTopology.Sphere.DoldDegree

@[expose] public section

/-!
# Degree of the normalized cap moment

Restrict the direction to the sphere of the span of the first contact
measure. If no moment vanishes, varying the volume fraction gives a
homotopy of sphere maps. Complementary caps have opposite moments,
so the map at half volume is odd. Its degree, and hence the degree at
every fraction, is odd by Dold's theorem.
-/

open MeasureTheory Set Metric ConvexBody
open scoped Topology Pointwise

namespace Dar.Cut
open Competitor

variable {n : ℕ} {C : ConvexBody (E n)}
  (hC : (interior (C : Set (E n))).Nonempty)
  {μ : Measure (U n)} [IsFiniteMeasure μ] {S : Submodule ℝ (E n)}

/-- Regard a unit vector in the span of the contact measure as a
direction in the ambient space. -/
def capDirection (u : sphere (0 : S) 1) : U n :=
  ⟨u.val.val, mem_sphere_zero_iff_norm.mpr (mem_sphere_zero_iff_norm.mp u.property)⟩

theorem continuous_capDirection : Continuous (capDirection (S := S)) :=
  (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

@[simp] theorem capDirection_neg (u : sphere (0 : S) 1) :
    capDirection (-u) = -capDirection u := rfl

variable (hμ : μ ≤ areaMeasure (n-1) C)
  (hs : Submodule.span ℝ (Subtype.val '' μ.support) = S)
  (hz : ∀ u : U n, u.val ∈ S → ∀ p : Ioo (0 : ℝ) 1, V hC μ u p ≠ 0)

noncomputable def unitFamily {α : Type*} [TopologicalSpace α] (m : α → E n)
    (hm : Continuous m) (hn : ∀ z, m z ≠ 0) (hS : ∀ z, m z ∈ S) :
    C(α, sphere (0 : S) 1) := by
  let f : α → S :=
    fun z => ⟨-NormedSpace.normalize (m z), S.neg_mem (S.smul_mem (‖m z‖⁻¹) (hS z))⟩
  have hf : Continuous f := by
    apply Continuous.subtype_mk
    exact ((hm.norm.inv₀ fun z => norm_ne_zero_iff.mpr (hn z)).smul hm).neg
  have hu (z) : f z ∈ sphere (0 : S) 1 := by
    rw [mem_sphere_zero_iff_norm, ← Submodule.norm_coe]
    change ‖-NormedSpace.normalize (m z)‖ = 1
    rw [norm_neg, NormedSpace.norm_normalize (hn z)]
  exact ⟨fun z => ⟨f z, hu z⟩, hf.subtype_mk hu⟩

theorem restrict_continuous (S : Submodule ℝ (E n)) (f : U n × Ioo (0 : ℝ) 1 → E n)
    (hf : Continuous f) :
    Continuous (fun z : sphere (0 : S) 1 × Ioo (0 : ℝ) 1 => f (capDirection z.1, z.2)) :=
  hf.comp (((continuous_capDirection (S := S)).comp continuous_fst).prodMk continuous_snd)

/-- The whole family before fixing the volume fraction. -/
noncomputable def normalized :
    C(sphere (0 : S) 1 × Ioo (0 : ℝ) 1, sphere (0 : S) 1) :=
  unitFamily (S := S) (fun z : sphere (0 : S) 1 × Ioo (0 : ℝ) 1 =>
      V hC μ (capDirection z.1) z.2)
    (restrict_continuous S _ (continuous_V hC μ))
    (fun z => hz (capDirection z.1) z.1.val.property z.2)
    (fun z => hs.le (V_mem hC (capDirection z.1) z.2 hμ))

/-- The sphere map defined by the negative normalized cap moment. -/
noncomputable def capG (p : Ioo (0 : ℝ) 1) :
    C(sphere (0 : S) 1, sphere (0 : S) 1) :=
  (normalized hC hμ hs hz).comp ⟨fun u => (u,p), continuous_id.prodMk continuous_const⟩

theorem capG_apply (p : Ioo (0 : ℝ) 1) (u : sphere (0 : S) 1) :
    (capG hC hμ hs hz p u).val.val =
      -NormedSpace.normalize (V hC μ (capDirection u) p) := rfl

theorem continuous_capG :
    Continuous (fun z : sphere (0 : S) 1 × Ioo (0 : ℝ) 1 => capG hC hμ hs hz z.2 z.1) :=
  (normalized hC hμ hs hz).continuous

private theorem family_homotopic {T : Type*} [TopologicalSpace T]
    (f : Ioo (0 : ℝ) 1 → C(T,T))
    (hf : Continuous (fun z : T × Ioo (0 : ℝ) 1 => f z.2 z.1))
    (p q : Ioo (0 : ℝ) 1) : (f p).Homotopic (f q) := by
  let : PathConnectedSpace (Ioo (0 : ℝ) 1) :=
    isPathConnected_iff_pathConnectedSpace.mp
      ((convex_Ioo (𝕜 := ℝ) (0:ℝ) 1).isPathConnected ⟨p,p.property⟩)
  let γ := PathConnectedSpace.somePath p q
  refine ⟨{
    toFun := fun z => f (γ z.1) z.2
    continuous_toFun := hf.comp (continuous_snd.prodMk (γ.continuous.comp continuous_fst))
    map_zero_left := fun u => by simp only [γ.source]
    map_one_left := fun u => by simp only [γ.target] }⟩

/-- Any two volume fractions give homotopic maps. -/
theorem capG_homotopic (p q : Ioo (0 : ℝ) 1) :
    (capG hC hμ hs hz p).Homotopic (capG hC hμ hs hz q) :=
  family_homotopic (capG hC hμ hs hz) (continuous_capG hC hμ hs hz) p q

/-- The fraction giving complementary caps of equal volume. -/
noncomputable def half : Ioo (0 : ℝ) 1 := ⟨1/2, by constructor <;> norm_num⟩

private theorem other_half : other half = half := by
  ext
  norm_num [other, half]

variable (hb : (∫ v : U n, v.val ∂μ) = 0)
include hb

/-- Reversing the normal and taking the complementary fraction
reverses the value of the normalized moment map. -/
theorem capG_neg (p : Ioo (0 : ℝ) 1) (u : sphere (0 : S) 1) :
    capG hC hμ hs hz (other p) (-u) = -capG hC hμ hs hz p u := by
  apply Subtype.ext
  apply Subtype.ext
  change (capG hC hμ hs hz (other p) (-u)).val.val = -(capG hC hμ hs hz p u).val.val
  rw [capG_apply, capG_apply, capDirection_neg, V_neg hC _ _ hμ hb, NormedSpace.normalize_neg]

theorem capG_half_neg (u : sphere (0 : S) 1) :
    capG hC hμ hs hz half (-u) = -capG hC hμ hs hz half u := by
  simpa only [other_half] using capG_neg hC hμ hs hz hb half u

/-- Odd degree persists throughout the whole family of cuts. -/
theorem capG_degree_odd [Nontrivial S] (p : Ioo (0 : ℝ) 1) :
    Odd (capG hC hμ hs hz p).sphereDegree := by
  rw [(capG_homotopic hC hμ hs hz p half).sphereDegree_eq]
  exact ContinuousMap.odd_sphereDegree_of_map_neg _ (capG_half_neg hC hμ hs hz hb)

/-- The rank hypothesis in the selection argument implies the
nontriviality required in the definition of sphere degree. -/
theorem capG_degree_odd_of_rank (hr : 2 ≤ Module.finrank ℝ S) (p : Ioo (0 : ℝ) 1) :
    letI : Nontrivial S := Module.finrank_pos_iff.mp (by omega : 0 < Module.finrank ℝ S)
    Odd (capG hC hμ hs hz p).sphereDegree := by
  let : Nontrivial S := Module.finrank_pos_iff.mp (by omega : 0 < Module.finrank ℝ S)
  exact capG_degree_odd hC hμ hs hz hb p

theorem capG_surjective [Nontrivial S] (p : Ioo (0 : ℝ) 1) :
    Function.Surjective (capG hC hμ hs hz p) := by
  apply ContinuousMap.surjective_of_sphereDegree_ne_zero
  obtain ⟨k,hk⟩ := capG_degree_odd hC hμ hs hz hb p
  omega

end Dar.Cut
