module

public import Dar.ShellFamily
public import Dar.RayExtension

@[expose] public section

/-!
# A common collar for varying support functions

Take a compact set of directions strictly inside a larger one. For
all sufficiently small scales, the regularized endpoints and every
intermediate point of the homotopy remain in a common radial band
over the larger set.
-/

open Module Set Filter Topology MeasureTheory Metric ConvexBody TopologicalSpace
open scoped RealInnerProductSpace NNReal Pointwise

namespace Dar.Boundary.Smoothing
open Competitor Vanishing Gibbs

variable {n : ℕ} [NeZero n] {I : Type} [TopologicalSpace I]
    {K : I → ConvexBody (E n)} {r R a b : ℝ}
    {A : Opens (U n)} {J B D : Set (U n)}

def patch (K : ConvexBody (E n)) (B : Set (U n)) :=
  {y | y ∈ annulus K (1/2) 3 ∧ normal K (Boundary.radial K y) ∈ B}

omit [NeZero n] in
private theorem near_unit {x : E n} {u : U n} {t δ : ℝ} (ht : t ∈ Icc (1/2:ℝ) 3)
    (hd : δ ≤ 1/4) (hx : dist x (t • u.val) < δ) :
    ‖x‖ ∈ Ioo (1/4:ℝ) 4 ∧ dist (NormedSpace.normalize x) u.val < 4*δ := by
  have ht' : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
  have he : ‖t • u.val‖ = t := by rw [norm_smul,Real.norm_of_nonneg ht'.le,
    norm_eq_of_mem_sphere u,mul_one]
  have hh := dist_norm_norm_le x (t • u.val)
  rw [he,Real.dist_eq,←dist_eq_norm] at hh
  have hb : ‖x‖ ∈ Ioo (1/4:ℝ) 4 := by
    obtain ⟨h₁,h₂⟩ := abs_lt.mp (hh.trans_lt hx)
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hn : ‖NormedSpace.normalize x‖ = 1 :=
    NormedSpace.norm_normalize_eq_one_iff.mpr (norm_pos_iff.mp
      (lt_trans (by norm_num) hb.1))
  refine ⟨hb,?_⟩
  have hw : dist (t • NormedSpace.normalize x) x = |‖x‖-t| := by
    have hz := dist_eq_norm (t • NormedSpace.normalize x) (‖x‖ • NormedSpace.normalize x)
    rw [← sub_smul,norm_smul,hn,mul_one,Real.norm_eq_abs,abs_sub_comm,
      NormedSpace.norm_smul_normalize] at hz
    exact hz
  have hi := dist_triangle (t • NormedSpace.normalize x) x (t • u.val)
  rw [dist_smul₀,Real.norm_of_nonneg ht'.le,hw] at hi
  linarith only [hi,hh,hx,mul_le_mul_of_nonneg_right ht.1
    (dist_nonneg (x:=NormedSpace.normalize x) (y:=u.val))]

structure Scale (K : ConvexBody (E n)) (A : Opens (U n)) (B D : Set (U n)) (a b h : ℝ) :
    Prop where
  positive : 0 < h
  mix_mem : ∀ z ∈ noiseBall n, ∀ s ∈ Icc (0:ℝ) 1, ∀ y ∈ patch K B,
    Gibbs.mix (potential K) h s y z ∈ rayDomain K a b D
  radius_mem : ∀ p ∈ Icc (1:ℝ) 2 ×ˢ noiseBall n, ∀ u ∈ B,
    radiusMap (potential K) h p u.val ∈ rayDomain K a b D
  radius_ne : ∀ p ∈ Icc (1:ℝ) 2 ×ˢ noiseBall n, ∀ u : U n,
    radiusMap (potential K) h p u.val ≠ 0
  cone : ∀ p ∈ Icc (1:ℝ) 2 ×ˢ noiseBall n, ∀ u ∈ B, ∀ s ∈ Icc (0:ℝ) 1,
    (1-s) • u.val + s • rayGauss K (radiusMap (potential K) h p u.val) ∈ radialCone A

namespace Family
variable (P : Family K r R)
include P

theorem patch_compact (i : I) (hB : IsCompact B) : IsCompact (patch (K i) B) := by
  let T := fun z : ℝ × U n => z.1 • z.2.val
  let S := Icc (1/2:ℝ) 3 ×ˢ B
  have ht : IsCompact (T '' S) :=
    (isCompact_Icc.prod hB).image (show Continuous T by unfold T; fun_prop)
  have e : patch (K i) B = gradient (Boundary.potential (K i)) ⁻¹' (T '' S) := by
    ext y
    constructor
    · rintro ⟨hy,hu⟩
      have hy' : y ≠ 0 := by
        intro h
        have h₀ := hy.1
        norm_num [h,gradient_zero] at h₀
      obtain ⟨_,he⟩ := P.rounded i
      refine ⟨(‖gradient (Boundary.potential (K i)) y‖,normal (K i) (Boundary.radial (K i) y)),
        ⟨hy,hu⟩,?_⟩
      dsimp only [T]
      rw [← rayGauss_eq (P.origin i) P.small he hy',rayGauss,NormedSpace.norm_smul_normalize]
    · rintro ⟨⟨t,u⟩,⟨ht,hu⟩,h⟩
      change t • u.val = gradient (Boundary.potential (K i)) y at h
      have ht' : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
      have hnorm : ‖gradient (Boundary.potential (K i)) y‖ = t := by
        rw [←h,norm_smul,Real.norm_of_nonneg ht'.le,norm_eq_of_mem_sphere u,mul_one]
      have hy' : y ≠ 0 := by
        intro h'
        rw [h',gradient_zero,norm_zero] at hnorm
        exact ht'.ne hnorm
      obtain ⟨_,he⟩ := P.rounded i
      have hdir : normal (K i) (Boundary.radial (K i) y) = u := by
        apply Subtype.ext
        rw [← rayGauss_eq (P.origin i) P.small he hy',rayGauss,←h,
          NormedSpace.normalize_smul_of_pos ht',normalize_at_unit]
      exact ⟨show ‖gradient (Boundary.potential (K i)) y‖ ∈ Icc (1/2:ℝ) 3 from
        hnorm.symm ▸ ht,hdir.symm ▸ hu⟩
  rw [e]
  exact (P.potential i).compact_preimage (potential_zero _) ht

theorem domain_compact (i : I) (ha : 0 < a) (hD : IsCompact D) :
    IsCompact (rayDomain (K i) a b D) := by
  have hS : IsCompact {y : E n | a ≤ ‖y‖ ∧ ‖y‖ ≤ b} := by
    refine (isCompact_closedBall (0:E n) b).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)) ?_
    exact fun y hy => mem_closedBall_zero_iff.mpr hy.2
  have hc : ContinuousOn (rayGauss (K i)) {y | a ≤ ‖y‖ ∧ ‖y‖ ≤ b} := by
    intro y hy
    have hv := (P.potential i).lip.choose_spec.continuous.continuousAt (x:=y)
    exact ((hv.norm.inv₀ (norm_ne_zero_iff.mpr
      (P.level_ne i (norm_pos_iff.mp (ha.trans_le hy.1))))).smul hv).continuousWithinAt
  let S := {y : E n | a ≤ ‖y‖ ∧ ‖y‖ ≤ b}
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have h := (((hD.image continuous_subtype_val).isClosed.preimage hc.domRestrict).isCompact.image
    (show Continuous (Subtype.val : S → E n) from continuous_subtype_val))
  change IsCompact (Subtype.val '' ((Subtype.val : S → E n) ⁻¹'
    (rayGauss (K i) ⁻¹' (Subtype.val '' D)))) at h
  rw [Subtype.image_preimage_coe] at h
  convert h using 1
  ext x
  simp only [S,rayDomain,mem_ofPred_eq,mem_inter_iff,mem_preimage]
  tauto

variable [Fact (finrank ℝ (E n) = n-1+1)]

set_option maxHeartbeats 900000 in
theorem scales (hB : IsCompact B) (hBD : B ⊆ interior D) (hDA : D ⊆ A) :
    ∃ a b h₀ : ℝ, 0 < a ∧ a < b ∧ 0 < h₀ ∧
      ∀ h ∈ Ioc 0 h₀, ∀ i, Scale (K i) A B D a b h := by
  obtain ⟨L,hL⟩ := P.lipschitz
  obtain ⟨δ,hδ,hd⟩ := hB.exists_cthickening_subset_open isOpen_interior hBD
  obtain ⟨η,hη,he⟩ := (hB.image continuous_subtype_val).exists_cthickening_subset_open
    (radialCone_open (m:=n-1) A) (image_subset_iff.mpr fun u hu =>
      mem_radialCone (hDA (interior_subset (hBD hu))))
  let d := min (1/4:ℝ) (min (δ/4) (η/4))
  have hp : 0 < d := by unfold d; positivity
  obtain ⟨h₀,hh₀,hh'⟩ := Gibbs.uniform_near n L hp
  let a := (1/4:ℝ)/(L+1:ℝ)
  let b := a+4/(R⁻¹^2/2)
  have ha : 0 < a := by unfold a; positivity
  refine ⟨a,b,h₀,ha,lt_add_of_pos_right _ (div_pos (by norm_num) P.parameter.positive),hh₀,?_⟩
  intro h hh i
  have hnear := hh' h hh (P.potential i) (hL i)
  have hu {x : E n} {u : U n} {t : ℝ} (ht : t ∈ Icc (1/2:ℝ) 3)
      (hx : dist (gradient (Boundary.potential (K i)) x) (t • u.val) < d) :
      x ≠ 0 ∧ dist (rayGauss (K i) x) u.val < 4*d ∧
        (u ∈ B → x ∈ rayDomain (K i) a b D) := by
    obtain ⟨hv,hn⟩ := near_unit ht (show d ≤ 1/4 from min_le_left _ _) hx
    have hz : x ≠ 0 := by intro h; norm_num [h,gradient_zero] at hv
    refine ⟨hz,hn,fun hb => ⟨?_,?_,?_⟩⟩
    · have hl := (hL i).dist_le_mul x 0
      rw [gradient_zero,dist_zero_right,dist_zero_right] at hl
      apply (div_le_iff₀ (by positivity : 0 < (L:ℝ)+1)).mpr
      linarith [hv.1,norm_nonneg x]
    · exact (P.norm_bound i x hv.2.le).trans (le_add_of_nonneg_left ha.le)
    · obtain ⟨_,hy⟩ := P.rounded i
      have hw := rayGauss_eq (P.origin i) P.small hy hz
      refine ⟨_,interior_subset (hd (thickening_subset_cthickening _ _
        (mem_thickening_iff.mpr ⟨u,hb,?_⟩))),hw.symm⟩
      rw [Subtype.dist_eq,←hw]
      exact hn.trans_le (by linarith [show d ≤ δ/4 from (min_le_right _ _).trans (min_le_left _ _)])
  have ht (p) (hp : p ∈ Icc (1:ℝ) 2 ×ˢ noiseBall n) (u : U n) :=
    hu (t:=p.1) (u:=u) ⟨by linarith [hp.1.1],by linarith [hp.1.2]⟩
      ((hnear p.2 hp.2).1 (p.1 • u.val))
  refine ⟨hh.1,?_,fun p hp u hB => (ht p hp u).2.2 hB,fun p hp u => (ht p hp u).1,?_⟩
  · rintro z hz s hs y ⟨hy,hB⟩
    have hy' : y ≠ 0 := by
      intro h
      have h₀ := hy.1
      norm_num [h,gradient_zero] at h₀
    obtain ⟨_,hy''⟩ := P.rounded i
    refine (hu (u:=normal (K i) (Boundary.radial (K i) y)) hy ?_).2.2 hB
    rw [←rayGauss_eq (P.origin i) P.small hy'' hy',rayGauss,
      NormedSpace.norm_smul_normalize]
    exact (hnear z hz).2 s hs y
  · intro p hp u hB s hs
    apply he
    apply thickening_subset_cthickening
    refine mem_thickening_iff.mpr ⟨_,mem_image_of_mem _ hB,?_⟩
    let x := rayGauss (K i) (radiusMap (Boundary.potential (K i)) h p u.val)
    have hw : dist x u.val < 4*d := (ht p hp u).2.1
    rw [dist_eq_norm,show (1-s) • u.val+s • x-u.val = s • (x-u.val) from by
      rw [sub_smul,one_smul,smul_sub]; abel,norm_smul,Real.norm_of_nonneg hs.1,←dist_eq_norm]
    exact (mul_le_of_le_one_left dist_nonneg hs.2).trans_lt
      (hw.trans_le (by linarith [show d ≤ η/4 from (min_le_right _ _).trans (min_le_right _ _)]))

end Family
end Dar.Boundary.Smoothing
