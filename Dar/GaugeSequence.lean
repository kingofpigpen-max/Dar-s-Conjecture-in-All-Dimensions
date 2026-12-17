module

public import Dar.GaugeFamily

@[expose] public section

/-!
# A compact family containing the tail of a sequence
-/

open Set ConvexBody Metric Filter Topology
open scoped Pointwise

namespace Dar.Boundary.Smoothing
open Competitor

variable {n : ℕ} {K Y : ConvexBody (E n)} {r R s : ℝ}

private theorem common_ball (hs : 0<s) (hi : (0:E n) ∈ interior (K : Set (E n))) :
    ∃ r R : ℝ, 0 < r ∧ r < s ∧ 0 < R ∧ ∀ Z : ConvexBody (E n), dist Z K < r →
      Metric.closedBall (0:E n) r ⊆ (Z : Set (E n)) ∧ (Z : Set (E n)) ⊆ closedBall 0 R := by
  obtain ⟨d,hd,hD⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hi)
  obtain ⟨M,hM⟩ := K.isCompact.isBounded.exists_norm_le
  let r := min (d/2) (s/2)
  have hr : 0<r := by unfold r; positivity
  have hm : M ≤ |M|+1 := (le_abs_self _).trans (by linarith)
  have h₁ : d • unitBall n ≤ K := SetLike.coe_subset_coe.mp ((radius_ball hd).subset.trans hD)
  have h₂ : K ≤ (|M|+1) • unitBall n := by
    refine SetLike.coe_subset_coe.mp ?_
    rw [radius_ball (show 0 < |M|+1 by positivity)]
    exact fun x hx => mem_closedBall_zero_iff.mpr ((hM x hx).trans hm)
  refine ⟨r,|M|+1+r,hr,(min_le_right _ _).trans_lt (half_lt_self hs),by positivity,?_⟩
  intro Z hZ
  have h (u : U n) := abs_le.mp ((abs_innerSupportFun_sphere_sub_le_dist Z K u).trans hZ.le)
  constructor
  · rw [← radius_ball hr]
    apply SetLike.coe_subset_coe.mpr
    apply le_iff_forall_innerSupportFun_sphere_le.mpr
    intro u
    rw [radius_support hr]
    have hd' := le_iff_forall_innerSupportFun_sphere_le.mp h₁ u
    rw [radius_support hd] at hd'
    linarith [(h u).1,show r ≤ d/2 from min_le_left _ _]
  · rw [← radius_ball (show 0 < |M|+1+r by positivity)]
    apply SetLike.coe_subset_coe.mpr
    apply le_iff_forall_innerSupportFun_sphere_le.mpr
    intro u
    rw [radius_support (by positivity)]
    have hu := le_iff_forall_innerSupportFun_sphere_le.mp h₂ u
    rw [radius_support (by positivity)] at hu
    linarith [(h u).2]

private theorem rounded_limit (hr : 0<r) (hs : r≤s) :
    ∃ W, Y+s • unitBall n = W+r • unitBall n := by
  refine ⟨Y+(s-r) • unitBall n,?_⟩
  rw [add_assoc]
  congr 1
  apply SetLike.coe_injective
  rw [coe_add,coe_smul,coe_smul,coe_smul,← (unitBall n).convex.add_smul
    (sub_nonneg.mpr hs) hr.le,sub_add_cancel]

theorem gauge_sequence {X : ℕ → ConvexBody (E n)} {t : ℕ → ℝ} (hs : 0<s)
    (hi : (0:E n) ∈ interior (↑(Y+s • unitBall n) : Set (E n)))
    (hX : Tendsto X atTop (𝓝 Y)) (ht : Tendsto t atTop (𝓝 s))
    {P : ℕ → Prop} (hP : ∀ᶠ i in atTop, P i) :
    ∃ (r R : ℝ) (ψ : ℕ → ℕ) (S : Set (ConvexBody (E n))),
      StrictMono ψ ∧ IsCompact S ∧ Family (fun i : S => i.val) r R ∧
      ∀ i, X (ψ i)+t (ψ i) • unitBall n ∈ S ∧ r ≤ t (ψ i) ∧ P (ψ i) := by
  let K : ℕ → ConvexBody (E n) := fun i => X i+t i • unitBall n
  let Z := Y+s • unitBall n
  have hK : Tendsto K atTop (𝓝 Z) := hX.add (ht.smul (tendsto_const_nhds (x:=unitBall n)))
  obtain ⟨r,R,hr,hrs,hR,h⟩ := common_ball hs hi
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (((Metric.tendsto_nhds.mp hK r hr).and (ht.eventually (lt_mem_nhds hrs))).and hP)
  let ψ : ℕ → ℕ := fun i => N+i
  have hψ : StrictMono ψ := fun _ _ h => Nat.add_lt_add_left h _
  let S := insert Z (range (K ∘ ψ))
  have hp (i) : dist (K (ψ i)) Z < r ∧ r < t (ψ i) := (hN _ (Nat.le_add_right N i)).1
  have he (i : S) :
      dist i.val Z < r ∧ ∃ W, i.val = W+r • unitBall n := by
    rcases i with ⟨i,hi'⟩
    rcases hi' with rfl | ⟨j,rfl⟩
    · exact ⟨by simpa using hr,rounded_limit hr hrs.le⟩
    · exact ⟨(hp j).1,rounded_limit hr (hp j).2.le⟩
  refine ⟨r,R,ψ,S,hψ,(hK.comp hψ.tendsto_atTop).isCompact_insert_range,?_,?_⟩
  · exact ⟨hr,hR,continuous_subtype_val,fun i => (h i.val (he i).1).1,
      fun i => (h i.val (he i).1).2,fun i => (he i).2⟩
  · exact fun i => ⟨Or.inr ⟨i,rfl⟩,(hp i).2.le,(hN _ (Nat.le_add_right N i)).2⟩

end Dar.Boundary.Smoothing
