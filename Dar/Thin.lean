module

public import Dar.DivisionBasic
public import Dar.Dilation
public import Dar.Lower

@[expose] public section

/-!
# Thin parallel strips and the lower-dimensional infimum

We compare a narrow strip with two cylinders. Both have the height of
the strip. Their bases are homothetic about an interior point of one of
the end sections. The comparison is uniform in the ratio of the heights
of the two strips. Thus no differentiability of the quantiles is needed.
-/

open MeasureTheory Set Filter Topology
open scoped Pointwise

namespace Dar.Division

variable {j : ℕ} {X Y : Set (ℝ × Space j)} {a b c d p w : ℝ}

private def dilate (x : Space j) (p : ℝ) (S : Set (Space j)) :=
  shift ((1-p) • x) (p • S)

private theorem vol_dilate (x : Space j) (hp : 0 ≤ p) (S : Set (Space j)) :
    volume.real (dilate x p S) = p ^ j * volume.real S := by
  unfold dilate
  rw [shift, Measure.real, Set.image_add_left, measure_preimage_add]
  exact volume_real_dilate S hp

private theorem compact_dilate (x : Space j) (p : ℝ) {S : Set (Space j)} (hc : IsCompact S) :
    IsCompact (dilate x p S) :=
  (hc.smul p).image (continuous_const.add continuous_id)

private theorem vol_prod (hab : a ≤ b) (S : Set (Space j)) :
    volume.real (Icc a b ×ˢ S) = (b-a)*volume.real S := by
  rw [Measure.real, Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul]
  exact congrArg (· * volume.real S) (Real.volume_real_Icc_of_le hab)

/-- Enclose every sufficiently short strip between homothetic cylinders.
The two large coordinates are the lower and upper heights. -/
theorem inner_cylinder (hX : IsCompact X) (cx : Convex ℝ X) {x : Space j}
    (hi : (a,x) ∈ interior X) (hp : 0 < p) (hp' : p < 1) :
    ∃ (R : Set (Space j)) (ε : ℝ), IsCompact R ∧ Convex ℝ R ∧ (interior R).Nonempty ∧
      0 < ε ∧ ∀ b, a < b → b < a+ε →
        Icc a b ×ˢ R ⊆ W X a b ∧ p ^ (2*j) * volume.real (W X a b) ≤
          (b-a)*volume.real R := by
  let S := Prod.mk a ⁻¹' X
  have hS : IsCompact S := by
    have he : S = Prod.snd '' (X ∩ Prod.fst ⁻¹' ({a} : Set ℝ)) := by
      ext y
      refine ⟨fun hy => ⟨(a,y), ⟨hy, rfl⟩, rfl⟩, ?_⟩
      rintro ⟨⟨t,z⟩, ⟨hz,ht⟩,rfl⟩
      change t = a at ht
      subst t
      exact hz
    rw [he]
    exact (hX.inter_right (isClosed_singleton.preimage continuous_fst)).image continuous_snd
  have cS : Convex ℝ S := by
    intro u hu v hv r s hr hs hrs
    have h := cx (show (a,u) ∈ X from hu) (show (a,v) ∈ X from hv) hr hs hrs
    rw [Prod.smul_mk, Prod.smul_mk, Prod.mk_add_mk, ← add_smul, hrs, one_smul] at h
    exact h
  have iS : (interior S).Nonempty :=
    ⟨x, interior_maximal (preimage_mono interior_subset)
      (isOpen_interior.preimage (continuous_const.prodMk continuous_id)) hi⟩
  have hsmall : 0 < 1-p := sub_pos.mpr hp'
  let l := fun t : ℝ => (a + (t-a)/(1-p), x)
  let r := fun t : ℝ => (a - p*(t-a)/(1-p), x)
  have hl : Continuous l := by unfold l; fun_prop
  have hr : Continuous r := by unfold r; fun_prop
  have hv : ∀ᶠ t in 𝓝 a, l t ∈ X ∧ r t ∈ X := by
    have hil : l a ∈ interior X := by simpa [l] using hi
    have hir : r a ∈ interior X := by simpa [r] using hi
    have h₁ : ∀ᶠ t in 𝓝 a, l t ∈ X := hl.continuousAt (mem_interior_iff_mem_nhds.mp hil)
    have h₂ : ∀ᶠ t in 𝓝 a, r t ∈ X := hr.continuousAt (mem_interior_iff_mem_nhds.mp hir)
    exact h₁.and h₂
  obtain ⟨ε,he,he'⟩ := Metric.mem_nhds_iff.mp hv
  refine ⟨dilate x p S,ε,compact_dilate x p hS,(cS.smul p).translate _,?_,he,?_⟩
  · change (interior (((1-p) • x) +ᵥ (p • S))).Nonempty
    rw [interior_vadd, interior_smul₀ hp.ne']
    exact iS.smul_set.vadd_set
  intro b hab hb
  have hloc (t : ℝ) (ht : t ∈ Icc a b) : l t ∈ X ∧ r t ∈ X := by
    apply he'
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    linarith only [ht.2,hb]
  constructor
  · rintro ⟨t,y⟩ ⟨ht,hy⟩
    rcases (show y ∈ dilate x p S from hy) with ⟨_, ⟨z,hz,rfl⟩, rfl⟩
    refine ⟨?_,ht⟩
    have h := cx (hloc t ht).1 (show (a,z) ∈ X from hz) hsmall.le hp.le (sub_add_cancel _ _)
    unfold l at h
    rw [Prod.smul_mk, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, smul_eq_mul,
      show (1-p)*(a+(t-a)/(1-p))+p*a = t by field_simp; ring] at h
    exact h
  · have hsub : W X a b ⊆ Icc a b ×ˢ dilate x p⁻¹ S := by
      rintro ⟨t,y⟩ ⟨hy, ht⟩
      refine ⟨ht, ?_⟩
      have h := cx (hloc t ht).2 (show (t,y) ∈ X from hy) hsmall.le hp.le (sub_add_cancel _ _)
      unfold r at h
      rw [Prod.smul_mk, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, smul_eq_mul,
        show (1-p)*(a-p*(t-a)/(1-p))+p*t = a by field_simp; ring] at h
      refine ⟨_, ⟨(1-p) • x + p • y, h, rfl⟩, ?_⟩
      change (1-p⁻¹) • x + p⁻¹ • ((1-p) • x + p • y) = y
      rw [smul_add, smul_smul, inv_smul_smul₀ hp.ne', ← add_assoc, ← add_smul,
        show 1 - p⁻¹ + p⁻¹*(1-p) = 0 by field_simp; ring, zero_smul, zero_add]
    have hvol := measureReal_mono (μ := volume) hsub
      (isCompact_Icc.prod (compact_dilate x p⁻¹ hS)).measure_lt_top.ne
    rw [vol_prod hab.le,vol_dilate x (inv_pos.mpr hp).le S] at hvol
    apply (mul_le_mul_of_nonneg_left hvol (pow_nonneg hp.le (2*j))).trans_eq
    rw [vol_dilate x hp.le, inv_pow, mul_comm 2 j, pow_mul]
    field_simp


/-- Summing the two included cylinders retains the whole sum of the
heights. Translating their lower faces to the same height retains the
smaller height in the intersection. -/
theorem cylinder_comparisons (hX : IsCompact X) (hY : IsCompact Y)
    (hab : a < b) (hcd : c < d) (P : Bodies j)
    (hk : Icc a b ×ˢ P.K ⊆ W X a b) (hl : Icc c d ×ˢ P.L ⊆ W Y c d) :
    (b-a+(d-c))*P.volumes.sumVol ≤ volume.real (W X a b + W Y c d) ∧
    ∃ z, min (b-a) (d-c)*P.M ≤ volume.real (W X a b ∩ shift z (W Y c d)) := by
  constructor
  · have hs : Icc (a+c) (b+d) ×ˢ (P.K+P.L) ⊆ W X a b + W Y c d := by
      rintro ⟨t,u⟩ ⟨ht,hu⟩
      change t ∈ Icc (a+c) (b+d) at ht
      rw [← Icc_add_Icc hab.le hcd.le] at ht
      obtain ⟨s,hs,r,hr,h⟩ := ht
      obtain ⟨x,hx,y,hy,h'⟩ := hu
      exact ⟨(s,x), hk ⟨hs,hx⟩,(r,y),hl ⟨hr,hy⟩,Prod.ext h h'⟩
    have h := measureReal_mono (μ := volume) hs
      ((compact_W hX a b).add (compact_W hY c d)).measure_lt_top.ne
    rw [vol_prod (add_le_add hab.le hcd.le), show b+d-(a+c) = b-a+(d-c) by ring] at h
    exact h
  · obtain ⟨v,hv⟩ := P.maximum.1
    let r := min (b-a) (d-c)
    have hsub : Icc a (a+r) ×ˢ (P.K ∩ shift v P.L) ⊆
        W X a b ∩ shift (a-c,v) (W Y c d) := by
      rintro ⟨t,u⟩ ⟨ht,hu⟩
      change t ∈ Icc a (a+r) at ht
      have h₁ : r ≤ b-a := min_le_left _ _
      have h₂ : r ≤ d-c := min_le_right _ _
      rcases hu with ⟨hu, y, hy,he⟩
      exact ⟨hk ⟨⟨ht.1,show t ≤ b by linarith only [h₁,ht.2]⟩,hu⟩,
        (t-a+c,y),hl ⟨⟨by change c ≤ t-a+c; linarith only [ht.1],
          by change t-a+c ≤ d; linarith only [h₂,ht.2]⟩,hy⟩,
        Prod.ext (by change a-c+(t-a+c) = t; ring) he⟩
    have hcap : volume (W X a b) < ⊤ := (compact_W hX a b).measure_lt_top
    have hf := lt_of_le_of_lt (measure_mono (inter_subset_left (s := W X a b)
      (t := shift (a-c,v) (W Y c d)))) hcap
    have h := measureReal_mono hsub hf.ne
    have hr : 0 ≤ r := le_min (sub_nonneg.mpr hab.le) (sub_nonneg.mpr hcd.le)
    change volume.real (P.K ∩ shift v P.L) = P.M at hv
    rw [vol_prod (le_add_of_nonneg_right hr),add_sub_cancel_left, hv] at h
    exact ⟨_,h⟩

private theorem length_factor {s r : ℝ} (hs : 0 < s) (hr : 0 < r)
    (hw : 1 / 2 < w) (hw' : w < 1) :
    (s*r)^w ≤ (w^w*(1-w)^(1-w)) * (s+r) * (min s r)^(2*w-1) := by
  apply (dar_iff_product (lt_min hs hr) (min_le_left s r) (min_le_right s r)).mp _ w hw hw'
  rcases le_total s r with h | h
  · rw [min_eq_left h,mul_div_cancel_left₀ _ hs.ne']
  · rw [min_eq_right h,mul_div_cancel_right₀ _ hr.ne',add_comm]

/-- Multiply the lower-dimensional bound by the interval inequality.
The common fraction t cancels because the sum of the exponents in
the numerator is 2w. -/
theorem strip_scalar {s r t u v H : ℝ} (G : Geometry) (hj : 1 ≤ j)
    (hw : 1/2 < w) (hw' : w < 1) (P : Bodies j)
    (hs : 0 < s) (hr : 0 < r) (ht : 0 < t) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hk : t*u ≤ s*volume.real P.K) (hl : t*v ≤ r*volume.real P.L)
    (hS : (s+r)*P.volumes.sumVol ≤ t*H)
    (hM : min s r * P.M ≤ t) :
    (G.data w).D j * (u*v)^w ≤ (w^w*(1-w)^(1-w))^(j+1) * H := by
  let c := w^w*(1-w)^(1-w)
  let δ := 2*w-1
  have hw₀ : 0 < w := by linarith
  have hw₁ : 0 < 1-w := sub_pos.mpr hw'
  have hδ : 0 < δ := by unfold δ; linarith
  have hc : 0 < c := by unfold c; positivity
  have hD := (G.best_bounds hw hw' hj).1.trans_le (G.best_bounds hw hw' hj).2.1
  have hbest := (G.best hw hw' (G.products w hw hw')).lower j hj P
  have hP : (G.data w).D j * P.volumes.prodVol ^ w ≤
      c ^ j * P.volumes.sumVol * P.M ^ δ :=
    (le_div_iff₀ (Real.rpow_pos_of_pos P.volumes.prod_pos _)).mp hbest
  have hm := length_factor hs hr hw hw'
  have hx : (t*t)*(u*v) ≤ (s*r)*P.volumes.prodVol := by
    change _ ≤ (s*r)*(volume.real P.K * volume.real P.L)
    rw [mul_mul_mul_comm t t u v, mul_mul_mul_comm s r]
    exact mul_le_mul hk hl (mul_nonneg ht.le hv) (mul_nonneg hs.le measureReal_nonneg)
  have ht' : (t*t)^w = t * t ^ δ := by
    rw [← sq, ← Real.rpow_natCast_mul ht.le, show (↑(2:ℕ) : ℝ)*w = 1 + δ by
      unfold δ; push_cast; ring, Real.rpow_add ht, Real.rpow_one]
  have hsize := P.volumes.sum_pos
  have hM₀ := P.posM
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos (mul_pos ht ht) w)
  calc
    _ = (G.data w).D j * ((t*t)*(u*v))^w := by rw [Real.mul_rpow (mul_nonneg ht.le ht.le) (mul_nonneg hu hv)]; ring
    _ ≤ (G.data w).D j * ((s*r)*P.volumes.prodVol)^w :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hx hw₀.le) hD.le
    _ = ((G.data w).D j * P.volumes.prodVol ^ w) * (s*r)^w := by
      rw [Real.mul_rpow (by positivity) P.volumes.prod_pos.le]; ring
    _ ≤ (c ^ j * P.volumes.sumVol * P.M ^ δ) *
        (c * (s+r) * (min s r)^δ) := mul_le_mul hP hm (by positivity) (by positivity)
    _ = c ^ (j+1) * ((s+r)*P.volumes.sumVol) * (min s r * P.M)^δ := by
      rw [pow_succ, Real.mul_rpow (by positivity) hM₀.le]; ring
    _ ≤ c ^ (j+1) * (t*H) * t ^ δ :=
      mul_le_mul (mul_le_mul_of_nonneg_left hS (by positivity))
        (Real.rpow_le_rpow (by positivity) hM hδ.le) (by positivity)
        (mul_nonneg (by positivity) ((mul_pos (add_pos hs hr) hsize).le.trans hS))
    _ = _ := by rw [ht']; unfold c; ring

/-- Equal fractions of two bodies can be confined to arbitrarily short
strips beginning at a fixed pair of interior heights. Only upper bounds
on their sum and their maximum overlap are used. -/
def ThinStrips (X Y : Set (ℝ × Space j)) : Prop :=
  ∃ a c : ℝ, (∃ x, (a,x) ∈ interior X) ∧ (∃ y, (c,y) ∈ interior Y) ∧
    ∀ ε : ℝ, 0 < ε → ∃ b d t : ℝ, a < b ∧ b < a+ε ∧ c < d ∧ d < c+ε ∧
      0 < t ∧ volume.real (W X a b) = t*volume.real X ∧
      volume.real (W Y c d) = t*volume.real Y ∧
      volume.real (W X a b + W Y c d) ≤ t*volume.real (X+Y) ∧
      ∀ z, volume.real (W X a b ∩ shift z (W Y c d)) ≤ t

/-- A pair admitting these strips satisfies the inequality with the
lower-dimensional best constant. The proof takes a scalar limit only. -/
theorem ThinStrips.lower (h : ThinStrips X Y) (G : Geometry) (hj : 1 ≤ j)
    (hw : 1/2 < w) (hw' : w < 1)
    (hx : IsCompact X) (hy : IsCompact Y) (cx : Convex ℝ X) (cy : Convex ℝ Y) :
    (G.data w).D j * (volume.real X * volume.real Y)^w ≤
      (w^w*(1-w)^(1-w))^(j+1) * volume.real (X+Y) := by
  obtain ⟨a,c,⟨x,hix⟩,⟨y,hiy⟩,hs⟩ := h
  let f (p : ℝ) := (G.data w).D j *
    ((p ^ (2*j) * volume.real X) * (p ^ (2*j) * volume.real Y))^w
  have hw₀ : 0 < w := by linarith
  have hcont : Continuous f :=
    continuous_const.mul (Continuous.rpow_const
      (((continuous_id.pow _).mul continuous_const).mul
       ((continuous_id.pow _).mul continuous_const)) (fun _ => Or.inr hw₀.le))
  have hbound : ∀ᶠ p in 𝓝[<] (1:ℝ), f p ≤
      (w^w*(1-w)^(1-w))^(j+1) * volume.real (X+Y) := by
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with p hp
    obtain ⟨R,e,hr,cr,ir,he,hr'⟩ := inner_cylinder hx cx hix hp.1 hp.2
    obtain ⟨S,g,hg,cg,ig,hg',hs'⟩ := inner_cylinder hy cy hiy hp.1 hp.2
    obtain ⟨b,d,t,hab,hb,hcd,hd,ht,hv,hwv,hvol,hshift⟩ := hs _ (lt_min he hg')
    obtain ⟨hk,hk'⟩ := hr' b hab (hb.trans_le (by gcongr; exact min_le_left _ _))
    obtain ⟨hl,hl'⟩ := hs' d hcd (hd.trans_le (by gcongr; exact min_le_right _ _))
    let P := Bodies.ofSets R S hr hg cr cg ir ig
    obtain ⟨hS,⟨z,hM⟩⟩ := cylinder_comparisons hx hy hab hcd P hk hl
    rw [hv, mul_left_comm] at hk'
    rw [hwv, mul_left_comm] at hl'
    exact strip_scalar G hj hw hw' P (sub_pos.mpr hab) (sub_pos.mpr hcd) ht
      (mul_nonneg (pow_nonneg hp.1.le _) measureReal_nonneg)
      (mul_nonneg (pow_nonneg hp.1.le _) measureReal_nonneg)
      hk' hl' (hS.trans hvol) (hM.trans (hshift z))
  have hlim : Tendsto f (𝓝[<] (1:ℝ)) (𝓝 (f 1)) := hcont.continuousWithinAt
  simpa only [f,one_pow,one_mul] using le_of_tendsto hlim hbound

end Dar.Division
