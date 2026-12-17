module

public import Dar.Connected
public import Dar.SupportClosure
public import Dar.Complement

@[expose] public section

/-!
# The two sets of normals

The open upper level set of the ratio of support functions is connected
by the mixed area comparison. The complement is connected because every
exposed face meets a plane in each contact family and the support of each
family lies in the closure of the opposite open set.
-/

open MeasureTheory Set
open scoped Pointwise

namespace Dar.Competitor
open Components

variable {j : ℕ} {P : Bodies (j+1)} {K L C : ConvexBody (E (j+1))} {w : ℝ}

/-- Lemma 6.1, with a common interval of levels for the two bodies. -/
theorem Position.connected_normals (pos : Position P K L C) (hj : 1 ≤ j)
    (hw : 1/2 < w) (hw' : w < 1) (hp : (model.data w).Minimizer w (j+1) P)
    (hd : (model.data w).D (j+1) < 1) :
    ∃ r : ℝ, 1 < r ∧ ∀ β ∈ Ico 1 r,
      IsConnected {u | β * h C u < h K u} ∧ IsConnected {u | h K u ≤ β * h C u} ∧
      IsConnected {u | β * h C u < h L u} ∧ IsConnected {u | h L u ≤ β * h C u} := by
  have hn := Nat.succ_pos j
  obtain ⟨μ,ν,hc,hc'⟩ := pos.contacts hn
  obtain ⟨hμ,hν⟩ := pos.support_closure hj hw hw' hp hd hc
  have hi := pos.inside
  rw [pos.inter,interior_inter] at hi
  obtain ⟨r,hr,ak,al,_⟩ := pos.mixed_area_comparison hj hw hw' hp hd
  obtain ⟨hk,hl⟩ := pos.strict_volumes hn model hw hw' hp hd
  rw [← pos.left] at hk
  rw [← pos.right] at hl
  have vk : (1:ℝ)^(j+1) * volume.real (C : Set (E (j+1))) < volume.real (K : Set (E (j+1))) := by
    simpa only [one_pow,pos.unit,one_mul] using hk
  have vl : (1:ℝ)^(j+1) * volume.real (C : Set (E (j+1))) < volume.real (L : Set (E (j+1))) := by
    simpa only [one_pow,pos.unit,one_mul] using hl
  have hK := superlevel_connected hj pos.inside hi.1 le_rfl hr vk ak
  have hL := superlevel_connected hj pos.inside hi.2 le_rfl hr vl al
  simp only [one_mul] at hK hL
  let a := volume.real (K : Set (E (j+1))) ^ ((↑(j+1 : ℕ) : ℝ)⁻¹)
  let b := volume.real (L : Set (E (j+1))) ^ ((↑(j+1 : ℕ) : ℝ)⁻¹)
  have ha : 1 < a := Real.one_lt_rpow hk (by positivity)
  have hb : 1 < b := Real.one_lt_rpow hl (by positivity)
  refine ⟨min r (min a b),lt_min hr (lt_min ha hb),?_⟩
  rintro β ⟨hβ,hβ'⟩
  obtain ⟨hbr,hba,hbb⟩ := (lt_min_iff.mp hβ').imp_right lt_min_iff.mp
  have hvK : β^(j+1) * volume.real (C : Set (E (j+1))) < volume.real (K : Set (E (j+1))) := by
    rw [pos.unit,mul_one]
    exact (pow_lt_pow_left₀ hba (zero_le_one.trans hβ) hn.ne').trans_eq
      (Real.rpow_inv_natCast_pow measureReal_nonneg hn.ne')
  have hvL : β^(j+1) * volume.real (C : Set (E (j+1))) < volume.real (L : Set (E (j+1))) := by
    rw [pos.unit,mul_one]
    exact (pow_lt_pow_left₀ hbb (zero_le_one.trans hβ) hn.ne').trans_eq
      (Real.rpow_inv_natCast_pow measureReal_nonneg hn.ne')
  have hf := Prism.all_faces_contact hn hw hw' hp hd pos hc
  exact ⟨superlevel_connected hj pos.inside hi.1 hβ hbr hvK ak,
    complement_connected hn hc pos.inter hL hμ (fun u => (hf u).1) hβ,
    superlevel_connected hj pos.inside hi.2 hβ hbr hvL al,
    complement_connected hn hc' (pos.inter.trans (inter_comm _ _)) hK hν (fun u => (hf u).2) hβ⟩

end Dar.Competitor
