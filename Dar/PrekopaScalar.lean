module

public import Dar.PrekopaLog

@[expose] public section

/-!
# Stability under a positive log-concave scalar multiplier
-/

open Set Filter Topology

namespace Dar.Prekopa

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {O : Set X} {Q : X → ℝ} {g : X → Operator E} {D : X → First X E} {H : X → Second X E}

private theorem derivative_log (ho : IsOpen O) (hq : ContDiffOn ℝ 2 Q O)
    (hp : ∀ x ∈ O, 0 < Q x) (x d : X) (t : ℝ) (ht : x+t • d ∈ O) :
    HasDerivAt (fun s : ℝ => Q (x+s • d))
      (Q (x+t • d) * fderiv ℝ (Real.log ∘ Q) (x+t • d) d) t := by
  have hl : ContDiffOn ℝ 2 (Real.log ∘ Q) O := hq.log (fun x hx => (hp x hx).ne')
  have hd := (scalar_line x d t (hl.contDiffAt (ho.mem_nhds ht))).exp
  rw [Function.comp_apply,Real.exp_log (hp _ ht)] at hd
  apply hd.congr_of_eventuallyEq
  have hc : Continuous (fun s : ℝ => x+s • d) := by fun_prop
  filter_upwards [hc.continuousAt.preimage_mem_nhds (ho.mem_nhds ht)] with s hs
  exact (Real.exp_log (hp _ hs)).symm

theorem Interior.scalar (h : Interior O O g D H) (hq : ContDiffOn ℝ 2 Q O)
    (hp : ∀ x ∈ O, 0 < Q x) (hl : ConcaveOn ℝ O (Real.log ∘ Q)) :
    ∃ D' H', Interior O O (fun x => Q x • g x) D' H' := by
  let q := Real.log ∘ Q
  let r := fderiv ℝ q
  let b := fderiv ℝ r
  have hc : ContDiffOn ℝ 2 q O := hq.log (fun x hx => (hp x hx).ne')
  have hc' (x) (hx : x ∈ O) : ContDiffAt ℝ 2 q x := hc.contDiffAt (h.isOpen.mem_nhds hx)
  have hr (x) (hx : x ∈ O) : ContDiffAt ℝ 1 r x := (hc' _ hx).fderiv_right (by norm_num)
  have hd (x) (hx : x ∈ O) (d : X) : ContinuousAt (fun y => r y d) x :=
    (hr _ hx).continuousAt.clm_apply continuousAt_const
  have hb (x) (hx : x ∈ O) (d e : X) : ContinuousAt (fun y => b y d e) x :=
    (((hr _ hx).continuousAt_fderiv (by norm_num)).clm_apply
      continuousAt_const).clm_apply continuousAt_const
  have hq' (x) (hx : x ∈ O) := (hq.contDiffAt (h.isOpen.mem_nhds hx)).continuousAt
  refine ⟨fun x => mulFirst (g x) (D x) (r x) (Q x) (Q x),
    fun x d e => mulSecond (g x) (D x) (H x) (r x) (Q x) (Q x) (Q x) d e +
      (Q x*b x d e) • g x, h.isOpen,h.compact,Subset.rfl,h.openS,h.convex,
    fun x hx => (hq' x hx).smul (h.cont x hx),?_,?_,?_,?_,?_,fun _ hx hnx => False.elim (hnx hx)⟩
  · intro x hx d
    exact ((hq' x hx).smul (h.first x hx d)).add
      (((hq' x hx).mul (hd x hx d)).smul (h.cont x hx))
  · intro x hx d e
    have hu := hq' x hx
    exact ((((hu.smul (h.second x hx d e)).add
      ((hu.mul (hd x hx d)).smul (h.first x hx e))).add
      ((hu.mul (hd x hx e)).smul (h.first x hx d))).add
      (((hu.mul (hd x hx d)).mul (hd x hx e)).smul (h.cont x hx))).add
      ((hu.mul (hb x hx d e)).smul (h.cont x hx))
  · intro x d t ht
    exact (derivative_log h.isOpen hq hp x d t ht).fun_smul (h.diff x d t ht)
  · intro x d e t ht
    have hu := derivative_log h.isOpen hq hp x d t ht
    have h₁ := hu.fun_smul (h.diff2 x d e t ht)
    have h₂ := (hu.fun_mul (scalar_line2 x d e t (hc' _ ht))).fun_smul (h.diff x d t ht)
    unfold mulFirst mulSecond
    simpa only [add_smul,add_assoc,Pi.add_apply] using! h₁.add h₂
  · intro x hx
    exact (h.nakano x hx).scalar _ (hp x hx) (hessian_nonpos h.isOpen hc hl hx)
      ((hc' x hx).isSymmSndFDerivAt (by simp))

end Dar.Prekopa
