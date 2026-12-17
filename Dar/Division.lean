module

public import Dar.DivisionWindows
public import Dar.DivisionRigidity
public import Dar.PrismFractions
public import Dar.PrismWindow
public import Dar.Thin

@[expose] public section

/-!
# Thin strips of a minimizing pair in the line case

Use medians and a second pair of quantiles just above them. The two
bodies are thereby divided into three pairs in the same volume fractions.
The sums have disjoint interiors. The bounds for the three independent
maximum overlaps follow from compression in the second body. Rigidity
then determines the overlap and sum volume of the middle pair.
-/

open Filter MeasureTheory Set
open scoped Pointwise Topology ENNReal

namespace Dar.Division

variable {j : ℕ} {X Y : Set (ℝ × Space j)} {a b c d : ℝ}

variable {P : Bodies (j + 1)} {G : Geometry} {w : ℝ}

private theorem three_parts (hx : IsCompact X) (hi : (interior X).Nonempty)
    {l r t : ℝ} (hlr : l < r) (hs : ∀ y ∈ X, y.1 ∈ Icc l r)
    (ha : F X a = (1/2)*volume.real X) (hb : F X b = (1/2+t)*volume.real X)
    (hab : a < b) (ht : t < 1/2) :
    l ≤ a ∧ b ≤ r ∧ volume.real (W X l a) = (1/2)*volume.real X ∧
      volume.real (W X a b) = t*volume.real X ∧
      volume.real (W X b r) = (1/2-t)*volume.real X := by
  have hv := positive_volume hx hi
  obtain ⟨hl,hr⟩ := F_endpoints hx hlr.le hs
  have h₁ : l ≤ a := by
    by_contra! h
    have h' := monotone_F hx h.le
    linarith only [h', hl, ha, hv]
  have h₂ : b ≤ r := by
    by_contra! h
    have h' := monotone_F hx h.le
    nlinarith only [h', hr, hb, mul_pos (sub_pos.mpr ht) hv]
  refine ⟨h₁,h₂,?_⟩
  rw [volume_W hx h₁, volume_W hx hab.le, volume_W hx h₂, hl, hr, ha, hb]
  constructor
  · ring
  constructor <;> ring

private theorem piece (V : Prism.Window P) {t : ℝ} (ht : 0 < t)
    (hx : volume.real (W V.X a b) = t*volume.real V.X)
    (hy : volume.real (W V.Y c d) = t*volume.real V.Y) :
    ∃ Q : Bodies (j+1), Q.volumes.prodVol = t^2 * P.volumes.prodVol ∧
      Q.volumes.sumVol = volume.real (W V.X a b + W V.Y c d) ∧
      IsGreatest (range fun z => volume.real (W V.X a b ∩ shift z (W V.Y c d))) Q.M := by
  obtain ⟨Q,hv,hs,hm⟩ := height_pair (compact_W V.hx a b) (compact_W V.hy c d)
    (convex_W V.cx a b) (convex_W V.cy c d)
    ((mul_pos ht (positive_volume V.hx ⟨0,V.ix⟩)).trans_eq hx.symm)
    ((mul_pos ht (positive_volume V.hy ⟨0,V.iy⟩)).trans_eq hy.symm)
  refine ⟨Q, ?_, hs, hm⟩
  rw [hv, hx, hy]
  change _ = t^2 * (volume.real P.K * volume.real P.L)
  rcases V.volumes with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> rw [h₁,h₂] <;> ring

/-- The median strip can be taken arbitrarily thin while its sum volume
and maximum overlap retain the same fractions as the two summands. -/
theorem thin_strips (hj : 2 ≤ j) (hw : 1/2 < w) (hw' : w < 1)
    (hp : (G.data w).Minimizer w (j+1) P) (V : Prism.Window P) :
    ThinStrips V.X V.Y := by
  have ix : (interior V.X).Nonempty := ⟨0,V.ix⟩
  have iy : (interior V.Y).Nonempty := ⟨0,V.iy⟩
  obtain ⟨s,r,hr,hs⟩ := height_bounds V.hy iy
  obtain ⟨a,c,ia,ic,fa,fc,h⟩ := fractions V.hx V.hy V.cx V.cy ix iy
  refine ⟨a,c,ia,ic,fun ε hε => ?_⟩
  obtain ⟨b,d,t,hab,hb,hcd,hd,ht,ht',fb,fd⟩ := h ε hε
  obtain ⟨la,br,xa,xb,xc⟩ := three_parts V.hx ix V.lt V.heights fa fb hab ht'
  obtain ⟨sc,dr,ya,yb,yc⟩ := three_parts V.hy iy hr hs fc fd hcd ht'
  have hh : (0 : ℝ) < 1/2 := by norm_num
  obtain ⟨A,va,sa,ma⟩ := piece V hh xa ya
  obtain ⟨B,vb,sb,mb⟩ := piece V ht xb yb
  obtain ⟨C,vc,sc',mc⟩ := piece V (sub_pos.mpr ht') xc yc
  have hsum := sum_volumes_le V.hx V.hy la hab.le br sc hcd.le dr
  rw [← sa, ← sb, ← sc', V.sum] at hsum
  have hmax := overlap_sum_le V.hy V.cy V.bound A.posM B.posM C.posM ma.1 mb.1 mc.1
  obtain ⟨hS,hM⟩ := middle_rigidity (show 1 ≤ j+1 by omega) hw hw' hp A B C hh ht
    (sub_pos.mpr ht') (by ring) va vb vc hsum hmax
  refine ⟨b,d,t,hab,hb,hcd,hd,ht,xb,yb,?_,fun z => ?_⟩
  · rw [← sb, V.sum, hS]
  · exact (mb.2 ⟨z,rfl⟩).trans_eq hM

end Dar.Division
