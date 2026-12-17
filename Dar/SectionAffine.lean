module

public import Dar.SectionGradients
public import Dar.AffineMidpoint

@[expose] public section

/-!
# Linearity of the limiting horizontal gradient

On a horizontal translate the midpoint defect is nonnegative. If its
linear part were nonzero, a fixed short step in the opposite direction
would decrease the defect by a fixed amount on every iterate.
-/

open Set Filter Topology MeasureTheory Metric
open scoped RealInnerProductSpace Pointwise NNReal

namespace Dar.Sections

variable {X ι : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] {D : Set X} {f : X → ℝ} {G : X → X} {E : Submodule ℝ X}
  {l : Filter ι} {h : ι → ℝ} {L : ι → X ≃L[ℝ] X} {α C : ℝ}

theorem Scale.lip (s : Scale l E D f G h L α C) {K : Set X} (hk : IsCompact K) :
    ∀ᶠ i in l, ∃ M : ℝ≥0, LipschitzOnWith M (horizontal E G h L i) K := by
  obtain ⟨r,hr,_,_,M,hm⟩ := s.profile.regular
  filter_upwards [s.shrink_compact hk (closedBall_mem_nhds (0:X) hr)] with i hi
  let P := (Real.sqrt (h i))⁻¹ • E.orthogonalProjectionOnto
  exact ⟨_,P.lipschitzWith.comp_lipschitzOnWith
    (hm.comp (L i).toContinuousLinearMap.lipschitzWith.lipschitzOnWith (fun x hx => hi x hx))⟩

omit [FiniteDimensional ℝ X] in
private theorem no_descent (d : X → ℝ) (hd : ∀ x, 0 ≤ d x) {b : X} {H : X →L[ℝ] X}
    (hb : ∀ x w, d (x+w) ≤ d x + ⟪b,w⟫ + ⟪H w,w⟫) : b = 0 := by
  have hn (w : X) : 0 ≤ ⟪b,w⟫ + ⟪H w,w⟫ := by
    let c := ⟪b,w⟫ + ⟪H w,w⟫
    by_contra! h
    have he (n : ℕ) : d (n • w) ≤ d 0 + (n:ℝ)*c := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [succ_nsmul,Nat.cast_succ]
        change d (n • w + w) ≤ _
        have hu : d (n • w + w) ≤ d (n • w) + c := by
          unfold c
          rw [← add_assoc]
          exact hb _ _
        linarith only [ih,hu]
    obtain ⟨n,hn⟩ := exists_nat_gt (d 0 / (-c))
    have ht := (div_lt_iff₀ (show 0 < -c from neg_pos.mpr h)).mp hn
    linarith only [ht,he n,hd (n • w)]
  have ht : ⟪b,b⟫ ≤ 0 := by
    have h₀ : Tendsto (fun t : ℝ => t*⟪H b,b⟫) (𝓝[>] 0) (𝓝 0) := by
      simpa using! ((continuous_id.mul continuous_const).tendsto (0:ℝ) :
        Tendsto (fun t : ℝ => t*⟪H b,b⟫) (𝓝 0) (𝓝 (0*⟪H b,b⟫))).mono_left
          (nhdsWithin_le_nhds (s := Ioi 0))
    apply ge_of_tendsto h₀
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hi := hn ((-t) • b)
    rw [real_inner_smul_right,map_smul,real_inner_smul_left,real_inner_smul_right] at hi
    apply le_of_mul_le_mul_left _ (show 0 < t from ht)
    linarith only [hi]
  exact (inner_self_eq_zero (𝕜 := ℝ)).mp (ht.antisymm real_inner_self_nonneg)

namespace Limit
variable [l.NeBot] {s : Scale l E D f G h L α C} {φ : X → ℝ} {g : X → E}
  (t : Limit s φ g) {H : E →L[ℝ] E}
include t

theorem continuous : ContinuousOn g (strip E α) := by
  intro x hx
  obtain ⟨K,⟨hk,hk'⟩,ho⟩ := (compact_basis_nhds x).mem_iff.mp ((open_strip E α).mem_nhds hx)
  have ht := (tendstoLocallyUniformlyOn_iff_forall_isCompact (open_strip E α)).mp t.grad K ho hk'
  have hc : ContinuousOn g K := ht.continuousOn ((s.lip hk').mono
    (fun _ hi => hi.choose_spec.continuousOn)).frequently
  exact (hc.continuousAt hk).continuousWithinAt

theorem gradient_midpoint
    (hshift : ∀ x ∈ strip E α, ∀ v : E, g (x+v.val) = g x + H v)
    (x) (hx : x ∈ strip E α) (y) (hy : y ∈ strip E α) :
    g (_root_.midpoint ℝ x y) = _root_.midpoint ℝ (g x) (g y) := by
  let z := _root_.midpoint ℝ x y
  have hz : z ∈ strip E α := (convex_strip E α).midpoint_mem hx hy
  let d := fun v : E => (φ (x+v.val) + φ (y+v.val))/2 - φ (z+v.val)
  have hd (v : E) : 0 ≤ d v := by
    have hm := t.midpoint (mem_strip_add hx v) (mem_strip_add hy v)
    rw [show _root_.midpoint ℝ (x+v.val) (y+v.val) = z+v.val by
      unfold z; simp only [midpoint_eq_smul_add,invOf_eq_inv]; module] at hm
    exact sub_nonneg.mpr hm
  apply Eq.symm
  apply sub_eq_zero.mp
  apply no_descent d hd (H := H)
  intro v w
  have hu (p : X) (hp : p ∈ strip E α) :
      φ (p+(v+w).val) ≤ φ (p+v.val) + ⟪g p,w⟫ + ⟪H v,w⟫ + ⟪H w,w⟫ := by
    have hh := t.support (mem_strip_add hp (v+w)) (-w)
    rw [hshift _ hp,map_add,Submodule.coe_neg,inner_neg_right,inner_add_left,inner_add_left,
      Submodule.coe_add,show p+(v.val+w.val)+ -w.val = p+v.val by abel] at hh
    rw [Submodule.coe_add]
    linarith only [hh]
  have hl := t.support (mem_strip_add hz v) w
  rw [hshift _ hz,inner_add_left,add_assoc] at hl
  have h₁ := hu x hx
  have h₂ := hu y hy
  unfold d z at *
  simp only [Submodule.coe_add,inner_sub_left,midpoint_eq_smul_add,invOf_eq_inv,real_inner_smul_left,
    inner_add_left] at hl h₁ h₂ ⊢
  linarith only [hl,h₁,h₂]

theorem linear (hshift : ∀ x ∈ strip E α, ∀ v : E, g (x+v.val) = g x + H v) :
    ∃ U : X →L[ℝ] E, U.comp E.subtypeL = H ∧ EqOn U g (strip E α) := by
  obtain ⟨R,hr⟩ := Transverse.extend_midpoint (open_strip E α) (convex_strip E α) t.continuous
    (t.gradient_midpoint hshift)
  have h₀ : (0:X) ∈ strip E α := by
    have hα := s.inner
    simp [strip,hα]
  have he (x : X) : R.contLinear x = R x := by
    simpa only [vadd_eq_add,add_zero,hr h₀,t.grad_zero] using (R.map_vadd 0 x).symm
  refine ⟨R.contLinear,?_,fun x hx => (he x).trans (hr hx)⟩
  apply ContinuousLinearMap.ext
  intro v
  have hv := mem_strip_add h₀ v
  have hh := hshift _ h₀ v
  rw [zero_add] at hv hh
  change R.contLinear v.val = H v
  rw [he,hr hv,hh,t.grad_zero,zero_add]

end Limit
end Dar.Sections
