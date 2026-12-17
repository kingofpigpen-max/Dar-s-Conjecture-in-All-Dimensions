module

public import Dar.Division
public import Dar.Model

@[expose] public section

/-!
# Cutting a cap off one summand

If a cap of the second body has volume t, its removal from the body
can lower the maximal overlap by at most t. At a normalized minimizer
with second volume greater than one, this bound must be strict.
-/

open MeasureTheory Set
open scoped Pointwise

namespace Dar.Prism
open Division

variable {j : ℕ} {P : Bodies (j+1)} {w : ℝ} {X Y : Set (ℝ × Space j)}

private theorem equal_parts (hx : IsCompact X) (hy : IsCompact Y)
    (cx : Convex ℝ X) (cy : Convex ℝ Y) (vx : 0 < volume.real X) (vy : 0 < volume.real Y)
    (prod : volume.real X * volume.real Y = P.volumes.prodVol)
    {l a s c f : ℝ} (hf : 0 < f) (fx : volume.real (W X l a) = f * volume.real X)
    (fy : volume.real (W Y s c) = f * volume.real Y) :
    ∃ Q : Bodies (j+1), Q.volumes.prodVol = f^2 * P.volumes.prodVol ∧
      Q.volumes.sumVol = volume.real (W X l a + W Y s c) ∧
      ∃ z, volume.real (W X l a ∩ shift z (W Y s c)) = Q.M := by
  obtain ⟨Q,hv,hs,hm⟩ := height_pair (compact_W hx l a) (compact_W hy s c)
    (convex_W cx l a) (convex_W cy s c) ((mul_pos hf vx).trans_eq fx.symm)
    ((mul_pos hf vy).trans_eq fy.symm)
  refine ⟨Q,?_,hs,hm.1⟩
  rw [hv,fx,fy,← prod]
  ring

theorem no_deletion (hw : 1/2 < w) (hw' : w < 1)
    (hp : (model.data w).Minimizer w (j+1) P)
    (hx : IsCompact X) (hy : IsCompact Y) (cx : Convex ℝ X) (cy : Convex ℝ Y)
    (ix : (interior X).Nonempty) (iy : (interior Y).Nonempty)
    (prod : volume.real X * volume.real Y = P.volumes.prodVol)
    (sum : volume.real (X+Y) = P.volumes.sumVol) (hY : 1 < volume.real Y)
    {c t : ℝ} (ht : 0 < t) (ht' : t < 1) (hc : F Y c = volume.real Y - t)
    (hb : ∀ z : ℝ × Space j, volume.real (X ∩ (z +ᵥ below Y c)) ≤ 1-t) : False := by
  have vx := positive_volume hx ix
  have vy := positive_volume hy iy
  let q := t / volume.real Y
  have hq : 0 < q := div_pos ht vy
  have hq' : q < t := div_lt_self ht hY
  have hqt : q * volume.real Y = t := div_mul_cancel₀ _ vy.ne'
  have hp' : 0 < 1-q := sub_pos.mpr (hq'.trans ht')
  obtain ⟨l,r,hlr,hsx⟩ := height_bounds hx ix
  obtain ⟨s,d,hsd,hsy⟩ := height_bounds hy iy
  obtain ⟨hl,hr⟩ := F_endpoints hx hlr.le hsx
  obtain ⟨hs,hd⟩ := F_endpoints hy hsd.le hsy
  obtain ⟨a,⟨la,ar⟩,ha⟩ := intermediate_value_Ioo hlr.le (continuous_F hx).continuousOn
    (show (1-q)*volume.real X ∈ Ioo (F X l) (F X r) by
      rw [hl,hr]; exact ⟨mul_pos hp' vx, by linarith [mul_pos hq vx]⟩)
  have sc : s ≤ c := by
    by_contra! h
    linarith only [monotone_F hy h.le,hs,hc,hY,ht']
  have cd : c ≤ d := by
    by_contra! h
    linarith only [monotone_F hy h.le,hd,hc,ht]
  have fx : volume.real (W X l a) = (1-q)*volume.real X := by
    rw [volume_W hx la.le,ha,hl,sub_zero]
  have fy : volume.real (W Y s c) = (1-q)*volume.real Y := by
    rw [volume_W hy sc,hc,hs,sub_zero,sub_mul,one_mul,hqt]
  have gx : volume.real (W X a r) = q*volume.real X := by
    rw [volume_W hx ar.le,hr,ha]; ring
  have gy : volume.real (W Y c d) = q*volume.real Y := by
    rw [volume_W hy cd,hd,hc,hqt]; ring
  obtain ⟨A,va,sa,z,hz⟩ := equal_parts hx hy cx cy vx vy prod hp' fx fy
  obtain ⟨B,vb,sb,u,hu⟩ := equal_parts hx hy cx cy vx vy prod hq gx gy
  have hA : A.M ≤ 1-t := by
    rw [← hz]
    refine le_trans (measureReal_mono ?_ (hx.inter_right
      ((compact_below hy c).vadd z).isClosed).measure_lt_top.ne) (hb z)
    rintro _ ⟨hx',y,hy',rfl⟩
    exact ⟨hx'.1,y,⟨hy'.1,hy'.2.2⟩,rfl⟩
  have hB : B.M ≤ t := by
    rw [← hu, ← hqt, ← gy]
    let : (volume : Measure (ℝ × Space j)).IsAddHaarMeasure := by
      rw [Measure.volume_eq_prod]
      infer_instance
    have he : volume (shift u (W Y c d)) = volume (W Y c d) := by
      rw [shift,Set.image_add_left,measure_preimage_add]
    refine le_trans (measureReal_mono inter_subset_right
      (by rw [he]; exact (compact_W hy c d).measure_lt_top.ne)) ?_
    exact (congrArg ENNReal.toReal he).le
  have hadd := sum_volumes_le hx hy la.le (le_refl a) ar.le sc (le_refl c) cd
  rw [← sa,← sb,sum] at hadd
  have hsum : A.volumes.sumVol + B.volumes.sumVol ≤ P.volumes.sumVol :=
    le_trans (add_le_add_left (le_add_of_nonneg_right measureReal_nonneg) _) hadd
  have hv := (div_le_one P.volumes.sum_pos).mpr hsum
  rw [add_div] at hv
  have hn : 1 ≤ j+1 := Nat.succ_pos j
  have ha' := piece_bound hn hw hw' hp A hp' va
  have hb' := (piece_bound hn hw hw' hp B hq vb).1
  have hm := mul_le_mul_of_nonneg_left (show A.M + B.M ≤ 1 by linarith only [hA,hB])
    (by linarith : 0 ≤ 2*w-1)
  have heq := (ha'.2 (by linarith only [hm,hv,hb'])).2
  linarith only [heq,hA,hq']

end Dar.Prism
