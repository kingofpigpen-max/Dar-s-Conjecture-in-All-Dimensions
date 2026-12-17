module

public import Dar.ActionMinimum
public import Dar.ActionSimilarity

@[expose] public section

/-!
# Uniformly convergent fields on varying parallel bodies

Normalize the radius of the parallel set. The possible normal and
shape pairs then lie in a fixed compact set. Uniform convergence of
the quadratic test on that set suffices for convergence of energies.
-/

open Set Metric ConvexBody TopologicalSpace Module MeasureTheory TauCeti Filter Topology
open scoped RealInnerProductSpace Pointwise ENNReal Manifold
namespace Dar.Boundary.Smoothing
open Competitor Vanishing ShapeTests

variable {n k : ℕ} [NeZero n] {Y : ConvexBody (E n)} {s : ℝ}
  {q : U n → ℝ} {v : C(U n,Blade n k)}

private noncomputable def test (w : C(U n,Blade n k)) (p : Data n) :=
  ⟪(exteriorPower.map k p.2.toLinearMap).toContinuousLinearMap (w p.1),w p.1⟫

omit [NeZero n] in
private theorem continuous_test : Continuous (fun p : C(U n,Blade n k) × Data n =>
    test p.1 p.2) := by
  have hc : Continuous (fun p : C(U n,Blade n k) × Data n => p.1 p.2.1) := by fun_prop
  exact (((continuous_exteriorPower (V := E n) k).comp continuous_snd.snd).clm_apply hc).inner hc

noncomputable def size (K : ConvexBody (E n)) :=
  ∫ _ : U n, (1:ℝ) ∂areaMeasure (n-1) K

omit [NeZero n] in
theorem continuous_size (n : ℕ) : Continuous (size (n:=n)) :=
  continuous_integral_areaMeasure (n-1) ⟨fun _ => 1,continuous_const⟩

theorem size_eq (hn : 2 ≤ n) (hi : (interior (Y : Set (E n))).Nonempty) :
    size Y = (surf Y).real univ := by
  rw [size,← area_map hn hi,integral_map (ae_normal hn hi)
    aestronglyMeasurable_const,integral_const,smul_eq_mul,mul_one]

private theorem action_error (hn : 2 ≤ n) (hs : 0 < s)
    (hi : (0:E n) ∈ interior (↑(Y+s • unitBall n) : Set (E n)))
    {w : C(U n,Blade n k)} {δ : ℝ} (he : ∀ p ∈ allowed n s, dist (test v p) (test w p) ≤ δ) :
    dist (action (Y+s • unitBall n) Y (fun _ => 1) univ v)
      (action (Y+s • unitBall n) Y (fun _ => 1) univ w) ≤ δ * size (Y+s • unitBall n) := by
  let := surf_finite hn ⟨0,hi⟩
  have hc (v : C(U n,Blade n k)) : Continuous (test v) :=
    by
      have h := (continuous_test (n:=n) (k:=k)).comp
        ((continuous_const (y:=v)).prodMk (continuous_id (X := Data n)))
      simpa only [Function.comp_def,id_eq] using h
  have ha (v : C(U n,Blade n k)) :
      action (Y+s • unitBall n) Y (fun _ => 1) univ v = sample s (test v) Y := by
    rw [action_univ hn ⟨0,hi⟩ continuous_const v.continuous]
    simp only [one_mul]
    rfl
  rw [ha,ha,dist_eq_norm,sample,sample,← integral_sub (integrable_shape_test hn ⟨0,hi⟩ hs rfl (hc v))
    (integrable_shape_test hn ⟨0,hi⟩ hs rfl (hc w)),size_eq hn ⟨0,hi⟩]
  apply norm_integral_le_of_norm_le_const
  filter_upwards [ae_allowed hn hi hs] with x hx
  exact (dist_eq_norm _ _).symm.le.trans (he _ hx)

variable {ι : Type*} {l : Filter ι} {X : ι → ConvexBody (E n)} {t : ι → ℝ}
  {w : ι → C(U n,Blade n k)}

theorem tendsto_field_fixed (hn : 2 ≤ n) (hk : k ≤ n) (hs : 0 < s)
    (hi : (0:E n) ∈ interior (↑(Y+s • unitBall n) : Set (E n)))
    (hX : Tendsto X l (𝓝 Y)) (hw : Tendsto w l (𝓝 v)) :
    Tendsto (fun i => action (X i+s • unitBall n) (X i) (fun _ => 1) univ (w i)) l
      (𝓝 (action (Y+s • unitBall n) Y (fun _ => 1) univ v)) := by
  let : CompactSpace (allowed n s) := isCompact_iff_compactSpace.mp (compact_allowed n s)
  let f : C(C(U n,Blade n k) × (allowed n s),ℝ) :=
    ⟨fun p => test p.1 p.2.val,by
      have h := (continuous_test (n:=n) (k:=k)).comp
        (continuous_fst.prodMk (continuous_subtype_val (p := (· ∈ allowed n s)) |>.comp continuous_snd))
      simpa only [Function.comp_def] using h⟩
  have hd := tendsto_iff_dist_tendsto_zero.mp ((f.curry.continuous.tendsto v).comp hw)
  have ht := hX.add (tendsto_const_nhds (x := s • unitBall n))
  have hm := (continuous_size n).continuousAt.tendsto.comp ht
  have herr := hd.mul hm
  rw [zero_mul] at herr
  have h₀ := (continuousAt_action hn hk hs hi (continuous_const (y := (1:ℝ)))
    v.continuous).tendsto.comp hX
  apply tendsto_iff_dist_tendsto_zero.mpr
  have he := herr.add (tendsto_iff_dist_tendsto_zero.mp h₀)
  rw [zero_add] at he
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ he
  filter_upwards [Convex.eventually_isOriginConvexBody_of_tendsto ht hi] with i hi'
  refine (dist_triangle _ (action (X i+s • unitBall n) (X i) (fun _ => 1) univ v) _).trans
    (add_le_add (action_error hn hs hi'.zero_mem_interior ?_) le_rfl)
  intro p hp
  exact ContinuousMap.dist_apply_le_dist (f := f.curry (w i)) (g := f.curry v) ⟨p,hp⟩

omit [NeZero n] in
theorem parallel_scale (X : ConvexBody (E n)) {r : ℝ} (hr : 0 < r) (hs : 0 < s) :
    (s/r) • (X+r • unitBall n) = (s/r) • X + s • unitBall n := by
  apply eq_iff_forall_innerSupportFun_sphere_eq.mpr
  intro u
  simp only [innerSupportFun_smul (div_nonneg hs.le hr.le),innerSupportFun_add,
    innerSupportFun_smul hr.le,innerSupportFun_smul hs.le]
  field_simp

theorem tendsto_field (hn : 2 ≤ n) (hk : k ≤ n-1) (hs : 0 < s)
    (hi : (0:E n) ∈ interior (↑(Y+s • unitBall n) : Set (E n)))
    (hX : Tendsto X l (𝓝 Y)) (ht : Tendsto t l (𝓝 s))
    (hw : Tendsto w l (𝓝 v)) :
    Tendsto (fun i => action (X i+t i • unitBall n) (X i) (fun _ => 1) univ (w i)) l
      (𝓝 (action (Y+s • unitBall n) Y (fun _ => 1) univ v)) := by
  have hc := (tendsto_const_nhds (x:=s)).div ht hs.ne'
  rw [div_self hs.ne'] at hc
  have hb := hc.smul hX
  rw [one_smul] at hb
  have he := (tendsto_field_fixed hn (by omega) hs hi hb hw).div
    (hc.pow (n-1-k)) (by simp)
  rw [one_pow,div_one] at he
  apply he.congr'
  filter_upwards [ht.eventually (lt_mem_nhds hs),
    Convex.eventually_isOriginConvexBody_of_tendsto
      (hX.add (ht.smul (tendsto_const_nhds (x:=unitBall n)))) hi] with i ht' hi'
  have hp := div_pos hs ht'
  simp only [Pi.div_apply]
  rw [← parallel_scale (X i) ht' hs,action_dilate hn ⟨0,hi'.zero_mem_interior⟩
    MeasurableSet.univ hp _ _ _ hk,mul_div_cancel_left₀ _ (pow_pos hp _).ne']

end Dar.Boundary.Smoothing
