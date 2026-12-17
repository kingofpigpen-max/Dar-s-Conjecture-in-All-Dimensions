module

public import Dar.Alternative
public import Dar.Uniqueness
public import PaperLib.Geometry.Convex.MixedVolume.MinkowskiPolytope

@[expose] public section

/-!
# An affine invariant test for selection

The two normalized mixed volumes below use the original bodies and
an arbitrary test body. Their difference is continuous independently
of any choice of maximum position. At a minimum it is exactly the
pairing of the test body with the corresponding contact measure,
multiplied by the exponent of the intersection volume.
-/

open MeasureTheory Filter Set ConvexBody
open scoped Topology Pointwise

namespace Dar
open Competitor

namespace Selection

variable {n : ℕ}

/-- The selection cost for the first member of the ordered pair. -/
noncomputable def cost (w : ℝ) (K L X : ConvexBody (E n)) : ℝ :=
  w * Dual.pair (areaMeasure (n-1) K) X / volume.real (K : Set (E n)) -
    Dual.pair (areaMeasure (n-1) (K + L)) X / volume.real (↑(K + L) : Set (E n))

private theorem mixed_pair (hn : 0 < n) (K X : ConvexBody (E n)) :
    Dual.pair (areaMeasure (n-1) K) X = mixedQuermassintegral 0 K X := by
  have h := mixedQuermassintegral_eq_inv_mul_integral_areaMeasure hn le_rfl K X
  rw [Nat.sub_self] at h
  exact h.symm

private theorem tuple (K X : ConvexBody (E n)) :
    mixedQuermassintegral 0 K X =
      mixedVolume (fun i : Fin n => if i.val + 1 < n then K else X) := by
  rw [mixedQuermassintegral_def]
  congr 1
  funext i
  by_cases hi : i.val + 1 < n
  · simp [hi]
  · simp [show i.val + 1 = n by omega]

/-- Homogeneity in the test body. -/
theorem cost_smul (hn : 0 < n) (w : ℝ) (K L X : ConvexBody (E n)) {c : ℝ} (hc : 0 ≤ c) :
    cost w K L (c • X) = c * cost w K L X := by
  simp only [cost, mixed_pair hn, mixedQuermassintegral_smul_right hn hc]
  ring

theorem sum_translate (a b : E n) (K L : ConvexBody (E n)) :
    (a +ᵥ K) + (b +ᵥ L) = (a+b) +ᵥ (K + L) := by
  apply ConvexBody.ext
  rw [coe_add, coe_vadd, coe_vadd, coe_vadd, coe_add]
  ext p
  constructor
  · rintro ⟨_, ⟨u,hu,rfl⟩, _, ⟨v,hv,rfl⟩, rfl⟩
    exact ⟨u + v, add_mem_add hu hv, add_add_add_comm a b u v⟩
  · rintro ⟨_, ⟨u,hu,v,hv,rfl⟩, rfl⟩
    exact ⟨a + u, ⟨u,hu,rfl⟩, b + v, ⟨v,hv,rfl⟩, add_add_add_comm a u b v⟩

/-- The two summands and the test body can be translated independently. -/
theorem cost_translate (hn : 0 < n) (w : ℝ) (a b x : E n) (K L X : ConvexBody (E n)) :
    cost w (a +ᵥ K) (b +ᵥ L) (x +ᵥ X) = cost w K L X := by
  simp only [cost, mixed_pair hn, sum_translate, mixedQuermassintegral_vadd, coe_vadd,
    Measure.real, measure_vadd]

private theorem mixed_map (e : E n ≃L[ℝ] E n) (K X : ConvexBody (E n)) :
    mixedQuermassintegral 0 (K.map e.toContinuousLinearMap) (X.map e.toContinuousLinearMap) =
      |LinearMap.det e.toLinearEquiv.toLinearMap| * mixedQuermassintegral 0 K X := by
  rw [tuple, tuple, mixedVolume_eq_convex_mixedVolume, mixedVolume_eq_convex_mixedVolume,
    ← Convex.mixedVolume_image_linearMap]
  congr 1
  funext i
  split <;> rw [coe_map] <;> rfl

private theorem volume_map (e : E n ≃L[ℝ] E n) (K : ConvexBody (E n)) :
    volume.real (↑(K.map e.toContinuousLinearMap) : Set (E n)) =
      |LinearMap.det e.toLinearEquiv.toLinearMap| * volume.real (K : Set (E n)) := by
  rw [coe_map]
  change volume.real (e '' (K : Set (E n))) = _
  rw [Measure.real, Measure.addHaar_image_continuousLinearEquiv, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _)]
  rfl

/-- Common nonsingular linear maps preserve the cost, including maps
with negative determinant. -/
theorem cost_map (hn : 0 < n) (w : ℝ) (e : E n ≃L[ℝ] E n) (K L X : ConvexBody (E n)) :
    cost w (K.map e.toContinuousLinearMap) (L.map e.toContinuousLinearMap)
      (X.map e.toContinuousLinearMap) = cost w K L X := by
  have hd : |LinearMap.det e.toLinearEquiv.toLinearMap| ≠ 0 := by
    rw [← LinearEquiv.coe_det]
    exact abs_ne_zero.mpr (Units.ne_zero _)
  have hsum : K.map e.toContinuousLinearMap + L.map e.toContinuousLinearMap =
      (K+L).map e.toContinuousLinearMap := by
    apply ConvexBody.ext
    rw [coe_add, coe_map, coe_map, coe_map, coe_add, Set.image_add]
  simp only [cost, hsum, mixed_pair hn, mixed_map e, volume_map e]
  rw [mul_left_comm w, mul_div_mul_left _ _ hd, mul_div_mul_left _ _ hd]

variable {α : Type*} {l : Filter α} {K L X : ConvexBody (E n)}
  {k m x : α → ConvexBody (E n)}

private theorem tendsto_mixed (hk : Tendsto k l (𝓝 K)) (hx : Tendsto x l (𝓝 X)) :
    Tendsto (fun i => mixedQuermassintegral 0 (k i) (x i)) l
      (𝓝 (mixedQuermassintegral 0 K X)) := by
  simp_rw [tuple]
  apply (continuous_mixedVolume.tendsto _).comp
    (f := fun i => fun b : Fin n => if b.val + 1 < n then k i else x i)
  apply tendsto_pi_nhds.mpr
  intro b
  by_cases hb : b.val + 1 < n
  · simpa only [hb, ite_true] using hk
  · simpa only [hb, ite_false] using hx

private theorem pos (hK : (interior (K : Set (E n))).Nonempty) :
    0 < volume.real (K : Set (E n)) :=
  ENNReal.toReal_pos ((isOpen_interior.measure_pos volume hK).trans_le
    (measure_mono interior_subset)).ne' K.isCompact.measure_lt_top.ne

/-- Joint continuity allows the limit test body to have empty interior. -/
theorem tendsto_cost (hn : 0 < n) (w : ℝ)
    (hK : (interior (K : Set (E n))).Nonempty)
    (hL : (interior (L : Set (E n))).Nonempty)
    (hk : Tendsto k l (𝓝 K)) (hl : Tendsto m l (𝓝 L)) (hx : Tendsto x l (𝓝 X)) :
    Tendsto (fun i => cost w (k i) (m i) (x i)) l (𝓝 (cost w K L X)) := by
  have hi : (interior (↑(K+L) : Set (E n))).Nonempty := by
    rw [coe_add]
    obtain ⟨u,hu⟩ := hK
    obtain ⟨v,hv⟩ := hL
    exact ⟨u+v, (interior_maximal (add_subset_add interior_subset interior_subset)
      isOpen_interior.add_right) (add_mem_add hu hv)⟩
  simp only [cost, mixed_pair hn]
  exact (((tendsto_mixed hk hx).const_mul w).div ((continuous_volume_real.tendsto K).comp hk)
    (pos hK).ne').sub ((tendsto_mixed (hk.add hl) hx).div
      ((continuous_volume_real.tendsto (K+L)).comp (hk.add hl)) (pos hi).ne')

theorem continuousAt_cost (hn : 0 < n) (w : ℝ)
    (hK : (interior (K : Set (E n))).Nonempty)
    (hL : (interior (L : Set (E n))).Nonempty) (X : ConvexBody (E n)) :
    ContinuousAt (fun z : ConvexBody (E n) × ConvexBody (E n) × ConvexBody (E n) =>
      cost w z.1 z.2.1 z.2.2) (K,L,X) :=
  tendsto_cost hn w hK hL continuous_fst.continuousAt
    (continuous_fst.comp continuous_snd).continuousAt (continuous_snd.comp continuous_snd).continuousAt

end Selection

open Selection

variable {n : ℕ} {P : Bodies n} {K L C : ConvexBody (E n)}
  {μ ν : Measure (U n)} {w : ℝ}

/-- The Euler identities hold for all continuous real tests.
Subtract the identities for the positive and negative parts. -/
theorem Competitor.Position.euler_continuous (pos : Position P K L C)
    (hn : 0 < n) (hw : 1/2 < w) (hw' : w < 1)
    (hp : (model.data w).Minimizer w n P) (hc : Contacts K L C μ ν)
    {f : U n → ℝ} (hf : Continuous f) :
    (∫ u, f u ∂areaMeasure (n-1) K) / (volume.real (K : Set (E n)) / w) -
      (2*w-1) * (∫ u, f u ∂μ) =
        (∫ u, f u ∂areaMeasure (n-1) (K+L)) / volume.real (↑(K+L) : Set (E n)) ∧
    (∫ u, f u ∂areaMeasure (n-1) L) / (volume.real (L : Set (E n)) / w) -
      (2*w-1) * (∫ u, f u ∂ν) =
        (∫ u, f u ∂areaMeasure (n-1) (K+L)) / volume.real (↑(K+L) : Set (E n)) := by
  let g := fun u => max (f u) 0
  let q := fun u => max (-f u) 0
  have hg : Test g := .continuous (hf.max continuous_const) (fun _ => le_max_right _ _)
  have hq : Test q := .continuous (hf.neg.max continuous_const) (fun _ => le_max_right _ _)
  have he (σ : Measure (U n)) [IsFiniteMeasure σ] :
      (∫ u, f u ∂σ) = (∫ u, g u ∂σ) - ∫ u, q u ∂σ := by
    rw [← integral_sub (hg.integrable σ) (hq.integrable σ)]
    apply integral_congr_ae
    exact Eventually.of_forall fun u => (posPart_sub_negPart (f u)).symm
  have hi := pos.inside
  rw [pos.inter, interior_inter] at hi
  have hd : 0 ∈ interior (↑(K+L) : Set (E n)) := by
    rw [coe_add]
    exact (interior_maximal (add_subset_add interior_subset interior_subset)
      isOpen_interior.add_right) ⟨0,hi.1,0,hi.2,zero_add _⟩
  have h₁ := pos.euler_lagrange hn model hw hw' hp hc hc.symm hg
  have h₂ := pos.euler_lagrange hn model hw hw' hp hc hc.symm hq
  simp only [area, Convex.lpSurfaceAreaMeasure_one_eq_areaMeasure hn K hi.1,
    Convex.lpSurfaceAreaMeasure_one_eq_areaMeasure hn L hi.2,
    Convex.lpSurfaceAreaMeasure_one_eq_areaMeasure hn (K+L) hd] at h₁ h₂
  have := hc.finite
  have := hc.symm.finite
  simp only [pos.left, pos.right, pos.sum, he, sub_div, mul_sub]
  constructor
  · linarith only [h₁.1, h₂.1]
  · linarith only [h₁.2, h₂.2]

/-- Identification with the contact pairing requires neither a new
choice of translation nor any restriction on the test body. -/
theorem Competitor.Position.cost_eq (pos : Position P K L C)
    (hn : 0 < n) (hw : 1/2 < w) (hw' : w < 1)
    (hp : (model.data w).Minimizer w n P) (hc : Contacts K L C μ ν)
    (X : ConvexBody (E n)) :
    cost w K L X = (2*w-1) * Dual.pair μ X ∧
    cost w L K X = (2*w-1) * Dual.pair ν X := by
  have he := pos.euler_continuous hn hw hw' hp hc
    (show Continuous (h X) from Convex.continuous_innerSupportFun_sphere X)
  simp only [cost, Dual.pair, add_comm L K]
  rw [div_div_eq_mul_div, div_div_eq_mul_div] at he
  constructor
  · linear_combination (n : ℝ)⁻¹ * he.1
  · linear_combination (n : ℝ)⁻¹ * he.2

end Dar
