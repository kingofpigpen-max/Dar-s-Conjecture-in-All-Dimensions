module

public import Dar.PerturbedScalar
public import Dar.PerturbedConvergence

@[expose] public section

/-!
# The limiting coefficient in the area comparison

The coefficient is invariant under separate translations. It is thus
enough to pass to the limit in the two summands separately. At zero
perturbation the extra powers of the product of the radii cancel.
-/

open MeasureTheory Set Filter Topology ConvexBody
open scoped Pointwise

namespace Dar.Perturbed
open Competitor

variable {n : ℕ} {w : ℝ} {P : Bodies n} {K₀ L₀ C₀ : ConvexBody (E n)}
variable {K L : ℕ → ConvexBody (E n)} {ε : ℕ → ℝ}

theorem factor_vadd (w ε : ℝ) (x y : E n) (K₀ L₀ K L : ConvexBody (E n)) :
    factor w ε K₀ L₀ (x +ᵥ K) (y +ᵥ L) = factor w ε K₀ L₀ K L := by
  simp only [factor,prefactor,ratio,v_vadd,T_vadd,Selection.sum_translate,
    Z_vadd,coe_vadd,Measure.real,measure_vadd]

private theorem cancel_powers {a b s t d : ℝ} (hw : 1/2 < w)
    (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) (ht : 0 < t) (hd : 0 < d) :
    (d * (t/s)⁻¹ / (w*a/(w*t) * (w*b/(w*t)))^w) ^ (1/(2*w-1)) / t =
      (d*s/(a*b)^w) ^ (1/(2*w-1)) := by
  have hw₀ : 0 < w := by linarith
  have hδ : 0 < 2*w-1 := by linarith
  have he : d * (t/s)⁻¹ / (w*a/(w*t) * (w*b/(w*t)))^w =
      d*s/(a*b)^w * t^(2*w-1) := by
    rw [inv_div,mul_div_mul_left _ _ hw₀.ne',mul_div_mul_left _ _ hw₀.ne',
      div_mul_div_comm,Real.div_rpow (mul_pos ha hb).le (mul_pos ht ht).le,
      Real.mul_rpow ht.le ht.le,Real.rpow_sub ht,Real.rpow_one,
      show 2*w = w+w by ring,Real.rpow_add ht]
    field_simp
  rw [he,Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul ht.le,
    one_div,mul_inv_cancel₀ hδ.ne',Real.rpow_one,mul_div_cancel_right₀ _ ht.ne']

theorem factor_zero (hn : 2 ≤ n) (hw : 1/2 < w) (hw' : w < 1)
    (pos : Position P K₀ L₀ C₀) (hp : (model.data w).Minimizer w n P) :
    factor w 0 K₀ L₀ K₀ L₀ = (model.data w).D n ^ (1/(2*w-1)) := by
  have hn' : 0 < n := by omega
  have h := (pos.perturbed_min hn hw hw' hp).toNormalized
  have ha := (pow_pos (v_pos h.left) n).trans_eq (v_pow hn' _)
  have hb := (pow_pos (v_pos h.right) n).trans_eq (v_pow hn' _)
  have hs := (pow_pos (h.sum_pos hn') n).trans_eq (v_pow hn' _)
  have ht := Real.rpow_pos_of_pos h.product_pos w
  simp only [factor,prefactor,zero_mul,add_zero,ratio,h.self_T hn,Z_zero]
  rw [cancel_powers hw ha hb hs ht (pow_pos (c_pos hw hw') _),hp.attained]
  change _ = P.volumes.quotient w n ^ (1/(2*w-1))
  rw [pos.left,pos.right,pos.sum,DarVolumes.quotient,show P.volumes.maxVol = 1 from hp.normalized,
    Real.one_rpow,mul_one]
  rfl

theorem tendsto_factor (hn : 2 ≤ n) (hw : 1/2 < w)
    (h₀ : Minimizer w 0 K₀ L₀ K₀ L₀)
    (hx : Tendsto K atTop (𝓝 K₀)) (hy : Tendsto L atTop (𝓝 L₀))
    (he : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun i => factor w (ε i) K₀ L₀ (K i) (L i)) atTop
      (𝓝 (factor w 0 K₀ L₀ K₀ L₀)) := by
  have hn' : 0 < n := by omega
  have hw₀ : 0 < w := by linarith
  have hδ : 0 < 2*w-1 := by linarith
  have h := h₀.toNormalized
  have ha := (pow_pos (v_pos h.left) n).trans_eq (v_pow hn' _)
  have hb := (pow_pos (v_pos h.right) n).trans_eq (v_pow hn' _)
  have hs := (pow_pos (h.v_Z_pos hn' 0) n).trans_eq (v_pow hn' _)
  have hr := h₀.ratio_pos hn'
  have hp := h.prefactor_pos hw le_rfl
  have hx' := (continuous_volume_real.tendsto _).comp hx
  have hy' := (continuous_volume_real.tendsto _).comp hy
  have hs' := (continuous_volume_real.tendsto _).comp
    ((continuous_Z.tendsto _).comp (he.prodMk_nhds (hx.add hy)))
  have ht := ((continuous_v.tendsto _).comp hx).mul ((continuous_v.tendsto _).comp hy)
  have ht' := ht.rpow_const (Or.inr hw₀.le)
  have hf : Tendsto (fun i => prefactor w (ε i) (K i) (L i)) atTop
      (𝓝 (prefactor w 0 K₀ L₀)) := (ht'.const_mul w).add (he.mul ht.sqrt)
  have hT := ((continuous_T hw₀.le K₀ L₀).tendsto _).comp
    (hx.prodMk_nhds (hy.prodMk_nhds he))
  have hr' : Tendsto (fun i => ratio w (ε i) K₀ L₀ (K i) (L i)) atTop
      (𝓝 (ratio w 0 K₀ L₀ K₀ L₀)) := hT.div hs' hs.ne'
  have hA := (hx'.const_mul w).div hf hp.ne'
  have hB := (hy'.const_mul w).div hf hp.ne'
  have hAB := (hA.mul hB).rpow_const (Or.inr hw₀.le)
  have hnz := Real.rpow_pos_of_pos (mul_pos (div_pos (mul_pos hw₀ ha) hp)
    (div_pos (mul_pos hw₀ hb) hp)) w
  have hnum := ((hr'.inv₀ hr.ne').const_mul (c w ^ n)).div hAB hnz.ne'
  exact (hnum.rpow_const (Or.inr (show 0 ≤ 1/(2*w-1) by positivity))).div ht'
    (Real.rpow_pos_of_pos h.product_pos w).ne'

theorem factor_limit (hn : 2 ≤ n) (hw : 1/2 < w) (hw' : w < 1)
    (pos : Position P K₀ L₀ C₀) (hp : (model.data w).Minimizer w n P)
    (hε : ∀ i, 0 < ε i) (hlim : Tendsto ε atTop (𝓝 0))
    (hmin : ∀ i, Minimizer w (ε i) K₀ L₀ (K i) (L i)) :
    Tendsto (fun i => factor w (ε i) K₀ L₀ (K i) (L i)) atTop
      (𝓝 ((model.data w).D n ^ (1/(2*w-1)))) := by
  have h₀ := pos.perturbed_min hn hw hw' hp
  obtain ⟨x,y,hx,hy⟩ := converge hn hw hw' h₀ hε hlim hmin
  rw [← factor_zero hn hw hw' pos hp]
  exact (tendsto_factor hn hw h₀ hx hy hlim).congr fun i => factor_vadd _ _ _ _ _ _ _ _

theorem factor_lt_inv (hn : 2 ≤ n) (hw : 1/2 < w) (hw' : w < 1)
    (pos : Position P K₀ L₀ C₀) (hp : (model.data w).Minimizer w n P)
    {b : ℝ} (hb : (model.data w).D n ^ (1/(2*w-1)) < b⁻¹) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Ioo (0:ℝ) δ, ∀ K L : ConvexBody (E n),
      Minimizer w ε K₀ L₀ K L → factor w ε K₀ L₀ K L < b⁻¹ := by
  by_contra! hh
  choose ε he X Y hm hbad using fun i : ℕ => hh (1 / ((i:ℝ)+1)) (by positivity)
  have ht : Tendsto ε atTop (𝓝 0) := squeeze_zero (fun i => (he i).1.le)
    (fun i => (he i).2.le) tendsto_one_div_add_atTop_nhds_zero_nat
  have hf := factor_limit hn hw hw' pos hp (fun i => (he i).1) ht hm
  exact hb.not_ge (ge_of_tendsto hf (Eventually.of_forall hbad))

theorem factor_bound (hn : 2 ≤ n) (hw : 1/2 < w) (hw' : w < 1)
    (pos : Position P K₀ L₀ C₀) (hp : (model.data w).Minimizer w n P)
    (hd : (model.data w).D n < 1) :
    ∃ b δ : ℝ, 1 < b ∧ 0 < δ ∧ ∀ ε ∈ Ioo (0:ℝ) δ, ∀ K L : ConvexBody (E n),
      Minimizer w ε K₀ L₀ K L → factor w ε K₀ L₀ K L < b⁻¹ := by
  obtain ⟨h₁,h₂,_⟩ := model.best_bounds hw hw' (show 1 ≤ n by omega)
  have hδ : 0 < 2*w-1 := by linarith
  have hD := h₁.trans_le h₂
  have hlt := Real.rpow_lt_one hD.le hd (show 0 < 1/(2*w-1) by positivity)
  obtain ⟨a,ha,ha'⟩ := exists_between hlt
  have hpos := (Real.rpow_pos_of_pos hD _).trans ha
  obtain ⟨δ,hδ',hh⟩ := factor_lt_inv hn hw hw' pos hp (b := a⁻¹) (by rwa [inv_inv])
  exact ⟨a⁻¹,δ,(one_lt_inv₀ hpos).mpr ha',hδ',hh⟩

end Dar.Perturbed
