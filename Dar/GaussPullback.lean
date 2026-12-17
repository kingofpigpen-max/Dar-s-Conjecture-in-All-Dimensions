module

public import Dar.Singular
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section

/-!
# A homotopy section for the radial Gauss map

On a prescribed open set of normals, take the nearest point of the body
to a sufficiently distant point on each ray. The distance varies
continuously so that the entire normal deformation stays in the open set.
This gives a right inverse up to homotopy, including on noncompact levels.
-/

open Set Metric
open scoped RealInnerProductSpace Topology

namespace Dar.Vanishing

noncomputable section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
abbrev RadialSphere (V : Type) [NormedAddCommGroup V] := ↥(sphere (0 : V) 1)

/-- The outward unit normal at each boundary point is given by the
map on radial directions. -/
def IsRadialGauss (K : Set V) (N : C(RadialSphere V,RadialSphere V)) : Prop :=
  ∀ (v u : RadialSphere V) (r : ℝ), 0 < r → r • v.val ∈ K →
    (∀ z ∈ K, ⟪u.val,z - r • v.val⟫ ≤ 0) → N v = u

/-- The restriction of the radial Gauss map to an open level and its preimage. -/
def gaussMap (N : C(RadialSphere V,RadialSphere V)) (A : Set (RadialSphere V)) : C(↥(N ⁻¹' A),↥A) :=
  ⟨fun x => ⟨N x.val,x.property⟩,by fun_prop⟩

namespace IsRadialGauss

variable {K : Set V} {N : C(RadialSphere V,RadialSphere V)} {A : Set (RadialSphere V)}

private theorem projection (hc : IsCompact K) (hv : Convex ℝ K) (he : K.Nonempty) :
    ∃ p : C(V,V), ∀ x, p x ∈ K ∧ ∀ y ∈ K, ⟪x - p x,y - p x⟫ ≤ 0 := by
  choose p hp hmin using exists_norm_eq_iInf_of_complete_convex he hc.isComplete hv
  have h (x : V) := (norm_eq_iInf_iff_real_inner_le_zero hv (hp x)).mp (hmin x)
  have hl : LipschitzWith 1 p := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm]
    have hy := h y (p x) (hp x)
    have hx := h x (p y) (hp y)
    rw [← neg_sub (p x) (p y),inner_neg_right] at hx
    have ha : ‖p x - p y‖ ^ 2 ≤ ⟪x - y,p x - p y⟫ := by
      rw [← real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_left]
      rw [inner_sub_left] at hx hy
      linarith
    nlinarith [ha.trans (real_inner_le_norm _ _),norm_nonneg (p x - p y),norm_nonneg (x-y)]
  exact ⟨⟨p,hl.continuous⟩,fun x => ⟨hp x,h x⟩⟩

private theorem cone (ha : IsOpen A) :
    ∃ B : Set V, IsOpen B ∧ (∀ u ∈ A, u.val ∈ B) ∧ 0 ∉ B ∧
      ∀ (x : V) (_ : x ∈ B) (hx : x ≠ 0),
        (⟨NormedSpace.normalize x,mem_sphere_zero_iff_norm.mpr
          (NormedSpace.norm_normalize hx)⟩ : RadialSphere V) ∈ A := by
  obtain ⟨O,hO,rfl⟩ : ∃ O : Set V, IsOpen O ∧ Subtype.val ⁻¹' O = A :=
    Topology.IsInducing.subtypeVal.isOpen_iff.mp ha
  refine ⟨{x : V | x ≠ 0 ∧ NormedSpace.normalize x ∈ O},?_,?_,fun h => h.1 rfl,
    fun _ h _ => h.2⟩
  · refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    have h : ContinuousAt (fun y : V => NormedSpace.normalize y) x :=
      (continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr hx.1)).smul continuousAt_id
    exact Filter.inter_mem (isOpen_ne.mem_nhds hx.1) (h (hO.mem_nhds hx.2))
  · intro u hu
    refine ⟨ne_zero_of_mem_unit_sphere u,?_⟩
    rwa [NormedSpace.normalize_eq_self_of_norm_eq_one
      (mem_sphere_zero_iff_norm.mp u.property)]

private theorem support_ne_zero (h0 : (0 : V) ∈ interior K)
    (u : RadialSphere V) {y : V} (hy : ∀ z ∈ K, ⟪u.val,z - y⟫ ≤ 0) : y ≠ 0 := by
  rintro rfl
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  have hz : (r / 2) • u.val ∈ ball (0 : V) r := by
    rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (half_pos hr),mem_sphere_zero_iff_norm.mp u.property,mul_one]
    exact half_lt_self hr
  have h := hy _ (hb hz)
  rw [sub_zero,real_inner_smul_right,real_inner_self_eq_norm_sq,
    mem_sphere_zero_iff_norm.mp u.property] at h
  linarith

/-- The radial Gauss map over every open set of normals has a section
up to homotopy. The argument also applies to a body with flat faces. -/
theorem section_homotopy (h : IsRadialGauss K N) (hc : IsCompact K) (hv : Convex ℝ K)
    (h0 : (0 : V) ∈ interior K) (ha : IsOpen A) :
    ∃ j : C(↥A,↥(N ⁻¹' A)), ((gaussMap N A).comp j).Homotopic (ContinuousMap.id A) := by
  obtain ⟨p,hp⟩ := projection hc hv ⟨0,interior_subset h0⟩
  obtain ⟨B,hB,hi,hz,hn⟩ := cone ha
  obtain ⟨R,hR,hb⟩ := hc.isBounded.exists_pos_norm_le
  let a (x : A) := infDist x.val.val Bᶜ / (2*R)
  have hd (x : A) : 0 < infDist x.val.val Bᶜ :=
    (hB.isClosed_compl.notMem_iff_infDist_pos ⟨0,hz⟩).mp
      (notMem_compl_iff.mpr (hi x.val x.property))
  have ha' (x : A) : 0 < a x := div_pos (hd x) (by positivity)
  have hac : Continuous a :=
    ((continuous_infDist_pt Bᶜ).comp (continuous_subtype_val.comp
      continuous_subtype_val)).div_const _
  let z (x : A) := (a x)⁻¹ • x.val.val
  let y (x : A) := p (z x)
  have hyc : Continuous y := p.continuous.comp
    ((hac.inv₀ fun x => (ha' x).ne').smul (continuous_subtype_val.comp continuous_subtype_val))
  let F (q : unitInterval × ↥A) := q.2.val.val - (q.1.val * a q.2) • y q.2
  have hFc : Continuous F := by unfold F; fun_prop
  have hF (q : unitInterval × ↥A) : F q ∈ B := by
    have ht : 0 ≤ q.1.val * a q.2 := mul_nonneg q.1.property.1 (ha' _).le
    have hty : ‖y q.2‖ ≤ R := hb _ (hp (z q.2)).1
    have he : dist q.2.val.val (F q) < infDist q.2.val.val Bᶜ := by
      unfold F
      rw [dist_eq_norm,sub_sub_cancel,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht]
      calc
        _ ≤ a q.2 * R := mul_le_mul
          (mul_le_of_le_one_left (ha' _).le q.1.property.2) hty (norm_nonneg _) (ha' _).le
        _ = infDist q.2.val.val Bᶜ / 2 := by unfold a; field_simp
        _ < _ := half_lt_self (hd _)
    by_contra hnot
    exact he.not_ge (infDist_le_dist_of_mem (mem_compl hnot))
  have hne (q) : F q ≠ 0 := fun e => hz (e ▸ hF q)
  let G (q : unitInterval × ↥A) : RadialSphere V :=
    ⟨NormedSpace.normalize (F q),mem_sphere_zero_iff_norm.mpr
      (NormedSpace.norm_normalize (hne q))⟩
  have hGc : Continuous G :=
    ((hFc.norm.inv₀ fun q => norm_ne_zero_iff.mpr (hne q)).smul hFc).subtype_mk _
  have hG (q) : G q ∈ A := hn _ (hF q) (hne q)
  have hs (x : A) (w : V) (hw : w ∈ K) : ⟪(G (1,x)).val,w - y x⟫ ≤ 0 := by
    have he : F (1,x) = a x • (z x - y x) := by
      change x.val.val - ((1:ℝ) * a x) • y x = _
      unfold z
      rw [one_mul,smul_sub,smul_inv_smul₀ (ha' x).ne']
    change ⟪‖F (1,x)‖⁻¹ • F (1,x),w - y x⟫ ≤ 0
    rw [real_inner_smul_left]
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
    rw [he,real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos (ha' _).le ((hp (z x)).2 w hw)
  have hyn (x : A) : y x ≠ 0 := support_ne_zero h0 _ (hs x)
  let v (x : A) : RadialSphere V :=
    ⟨NormedSpace.normalize (y x),mem_sphere_zero_iff_norm.mpr
      (NormedSpace.norm_normalize (hyn x))⟩
  have hvc : Continuous v :=
    ((hyc.norm.inv₀ fun x => norm_ne_zero_iff.mpr (hyn x)).smul hyc).subtype_mk _
  have hv' (x : A) : N (v x) = G (1,x) := by
    have he : ‖y x‖ • (v x).val = y x := NormedSpace.norm_smul_normalize _
    apply h (v x) _ ‖y x‖ (norm_pos_iff.mpr (hyn x))
    · rw [he]
      exact (hp _).1
    · rw [he]
      exact hs x
  let j : C(↥A,↥(N ⁻¹' A)) :=
    ⟨fun x => ⟨v x,show N (v x) ∈ A from (hv' x).symm ▸ hG (1,x)⟩,hvc.subtype_mk _⟩
  refine ⟨j,ContinuousMap.Homotopic.symm ⟨{
    toFun := fun q => ⟨G q,hG q⟩
    continuous_toFun := hGc.subtype_mk _
    map_zero_left := ?_
    map_one_left := ?_ }⟩⟩
  · intro x
    refine Subtype.ext (Subtype.ext ?_)
    change NormedSpace.normalize (x.val.val - ((0:ℝ) * a x) • y x) = x.val.val
    rw [zero_mul,zero_smul,sub_zero,NormedSpace.normalize_eq_self_of_norm_eq_one
      (mem_sphere_zero_iff_norm.mp x.val.property)]
  · exact fun x => Subtype.ext (hv' x).symm

/-- Surjectivity on real reduced singular homology, in every degree. -/
theorem surjective (h : IsRadialGauss K N) (hc : IsCompact K) (hv : Convex ℝ K)
    (h0 : (0 : V) ∈ interior K) (ha : IsOpen A) (k : ℕ) :
    Function.Surjective (singularMap k (gaussMap N A)) := by
  obtain ⟨j,hj⟩ := h.section_homotopy hc hv h0 ha
  have e := singularMap_homotopic k hj
  rw [singularMap_comp,singularMap_id] at e
  exact fun x => ⟨singularMap k j x,LinearMap.congr_fun e x⟩

/-- Pullback by the normal map detects nonzero cohomology classes. -/
theorem injective (h : IsRadialGauss K N) (hc : IsCompact K) (hv : Convex ℝ K)
    (h0 : (0 : V) ∈ interior K) (ha : IsOpen A) (k : ℕ) :
    Function.Injective (fun φ : Module.Dual ℝ (singularGroup k A) =>
      φ.comp (singularMap k (gaussMap N A))) := by
  intro φ ψ he
  ext x
  obtain ⟨y,rfl⟩ := h.surjective hc hv h0 ha k x
  exact LinearMap.congr_fun he y

end IsRadialGauss

end

end Dar.Vanishing
