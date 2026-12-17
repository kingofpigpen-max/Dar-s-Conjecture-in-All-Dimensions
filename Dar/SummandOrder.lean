module

public import Dar.CurvatureApprox
public import Dar.CurvatureDensityOrder

@[expose] public section

/-!
# Curvature measures of Minkowski summands

Approximate the second summand by smooth strictly convex bodies, keeping
the parallel radius of the first one fixed. Translation invariance removes
the choice of origins, and invariance under a change of core identifies
the densities on the enlarged sum.
-/

open Set ConvexBody Filter Topology MeasureTheory
open scoped RealInnerProductSpace Pointwise NNReal
namespace Dar.Boundary
open Competitor

variable {n k : ℕ} [NeZero n] {K L Y B : ConvexBody (E n)} {s t d : ℝ}

private theorem centered_order (hn : 2 ≤ n) (hk : k ≤ n)
    (hi : (0 : E n) ∈ interior (K : Set (E n)))
    (hs : 0 < s) (he : K = Y+s • unitBall n)
    (hb : (0 : E n) ∈ interior (B : Set (E n)))
    {f : U n → ℝ} (hf : Continuous f) (hpos : ∀ u, 0 ≤ f u) (v : Blade n k) :
    curvatureValue K Y f v ≤ curvatureValue (K+B) (Y+B) f v := by
  have hsum (X : ConvexBody (E n)) : K+X = (Y+X)+s • unitBall n := by
    rw [he,add_right_comm]
  have hj : (0 : E n) ∈ interior (↑((Y+B)+s • unitBall n) : Set (E n)) := by
    rw [←hsum]
    simpa only [one_smul] using interior_add_summand hi (B := B) (interior_subset hb) 1
  obtain ⟨r,_,hr,hz⟩ := exists_seq_strictAnti_tendsto' (show (0:ℝ) < 1 by norm_num)
  choose M hM hD using fun i => exists_isC2Plus_dist_lt B (hr i).1
  have ht : Tendsto M atTop (𝓝 B) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun i => (hD i).le) hz
  have hlim : Tendsto (fun i => curvatureValue (K+M i) (Y+M i) f v)
      atTop (𝓝 (curvatureValue (K+B) (Y+B) f v)) := by
    simp_rw [hsum]
    exact (continuousAt_curvatureValue hn hk hs hj hf v).tendsto.comp
      ((tendsto_const_nhds (x := Y)).add ht)
  apply ge_of_tendsto hlim
  filter_upwards [Convex.eventually_isOriginConvexBody_of_tendsto ht hb] with i hi'
  exact SmoothSummand.order hn hi hs he (interior_subset hi'.zero_mem_interior) (hM i) hf hpos v

omit [NeZero n] in
private theorem sum_interior (hi : (interior (K : Set (E n))).Nonempty)
    (B : ConvexBody (E n)) : (interior (↑(K+B) : Set (E n))).Nonempty := by
  obtain ⟨b,hb⟩ := B.nonempty
  have h : (b +ᵥ (K : Set (E n))) ⊆ (↑(K+B) : Set (E n)) := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨x,hx,b,hb,add_comm _ _⟩
  apply Set.Nonempty.mono (interior_mono h)
  rw [interior_vadd]
  exact hi.image _

theorem summand_curvatureValue (hn : 2 ≤ n) (hk : k ≤ n)
    (hi : (interior (K : Set (E n))).Nonempty)
    (hs : 0 < s) (he : K = Y+s • unitBall n)
    (hb : (interior (B : Set (E n))).Nonempty)
    {f : U n → ℝ} (hf : Continuous f) (hpos : ∀ u, 0 ≤ f u) (v : Blade n k) :
    curvatureValue K Y f v ≤ curvatureValue (K+B) (Y+B) f v := by
  obtain ⟨a,ha⟩ := hi
  obtain ⟨b,hb'⟩ := hb
  have h₁ : (0:E n) ∈ interior (↑(-a +ᵥ K) : Set (E n)) := by
    rw [coe_vadd,interior_vadd]
    exact ⟨a,ha,neg_add_cancel a⟩
  have h₂ : (0:E n) ∈ interior (↑(-b +ᵥ B) : Set (E n)) := by
    rw [coe_vadd,interior_vadd]
    exact ⟨b,hb',neg_add_cancel b⟩
  have he' : -a +ᵥ K = (-a +ᵥ Y)+s • unitBall n := by rw [he,body_vadd_left]
  have h := centered_order hn hk h₁ hs he' h₂ hf hpos v
  rwa [body_vadd_sum,body_vadd_sum,curvatureValue_shift hn ⟨a,ha⟩,
    curvatureValue_shift hn (sum_interior ⟨a,ha⟩ B)] at h

/-- In each degree, the enlarged sum dominates the corresponding
curvature measure of the second summand. -/
theorem summand_order (hn : 2 ≤ n) (hk : k ≤ n)
    (hi : (interior (K : Set (E n))).Nonempty)
    (hj : (interior (L : Set (E n))).Nonempty)
    (ht : 0 < t) (hf : L = B+t • unitBall n) (hd : 0 < d)
    {η : Measure (U n)} [IsFiniteMeasure η]
    (hL : (joint L).map Prod.fst ≪ η)
    (hZ : (joint (K+L+d • unitBall n)).map Prod.fst ≪ η)
    {Y H : U n → CurvatureOp n k}
    (hy : CurvatureDensity η L B k Y)
    (hh : CurvatureDensity η (K+L+d • unitBall n) (K+L) k H) :
    ∀ᵐ u ∂η, ∀ x : Blade n k, ⟪Y u x,x⟫ ≤ ⟪H u x,x⟫ := by
  have hiZ := (sum_interior hi L).mono (interior_mono (parallel_subset (K+L) d))
  apply curvature_density_order hn hj hiZ hL hZ hy hh
  intro f hfc hpos v
  have hb := hi.mono (interior_mono (parallel_subset K d))
  have h := summand_curvatureValue hn hk hj ht hf hb hfc hpos v
  have he₁ : K+L+d • unitBall n = ((K+B)+d • unitBall n)+t • unitBall n := by
    rw [hf]; ac_rfl
  have he₂ : K+L = (K+B)+t • unitBall n := by rw [hf,add_assoc]
  rw [← add_assoc,add_comm L K,← add_assoc,add_comm B K,
    curvatureValue_core hiZ hd.le ht he₁] at h
  refine h.trans_eq ?_
  conv_rhs => arg 2; rw [he₂]
  exact (curvatureValue_core hiZ ht.le hd (by rw [← he₂]) f v).symm

end Dar.Boundary
