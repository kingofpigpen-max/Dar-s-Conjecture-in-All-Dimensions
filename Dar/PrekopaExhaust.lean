module

public import Dar.PrekopaCut

@[expose] public section

/-!
# Approximation from within

Strictly separate the frontier from a prescribed compact subset by
finitely many affine functions. Multiplication by the corresponding
cutoffs yields a regular weight equal to the original on this subset.
-/

open Set Filter Topology

namespace Dar.Prekopa
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] {O S K : Set X}

namespace Cut

def region (O : Set X) (s : Finset (Cut X)) := {x ∈ O | ∀ q ∈ s, 0 < q.height x}

noncomputable def product (s : Finset (Cut X)) (x : X) := ∏ q ∈ s, q.factor x

theorem product_cont (s : Finset (Cut X)) : Continuous (product s) :=
  continuous_finsetProd _ (fun q _ => q.factor_cont)

theorem product_bounds (s : Finset (Cut X)) (x : X) : product s x ∈ Icc (0:ℝ) 1 := by
  refine ⟨Finset.prod_nonneg (fun q _ => q.nonneg x),?_⟩
  simpa [product] using Finset.prod_le_prod₀ (s := s) (fun q _ => q.nonneg x)
    (fun q _ => q.bound x)

private theorem separate (ho : IsOpen O) (hc : Convex ℝ O) (hk : IsCompact K)
    (hne : K.Nonempty) (hs : K ⊆ O) {z : X} (hz : z ∉ O) :
    ∃ q : Cut X, q.height z < 0 ∧ ∀ x ∈ K, 1 ≤ q.height x := by
  obtain ⟨f,hf⟩ := geometric_hahn_banach_point_open hc ho hz
  obtain ⟨y,hy,hm⟩ := hk.exists_isMinOn hne f.continuous.continuousOn
  let c := (f y - f z)/2
  have hp : 0 < c := half_pos (sub_pos.mpr (hf _ (hs hy)))
  refine ⟨⟨c⁻¹ • f,c⁻¹ * f z + 1⟩,?_,?_⟩
  · simp only [height,smul_apply,smul_eq_mul]
    linarith
  · intro x hx
    simp only [height,smul_apply,smul_eq_mul]
    have hh : 2 ≤ c⁻¹ * (f x - f z) := by
      rw [le_inv_mul_iff₀ hp]
      unfold c
      linarith only [show f y ≤ f x from hm hx]
    linarith

theorem fit (ho : IsOpen O) (hc : Convex ℝ O) (hb : IsCompact (closure O)) (hk : IsCompact K)
    (hne : K.Nonempty) (hs : K ⊆ O) :
    ∃ s : Finset (Cut X), closure (region O s) ⊆ O ∧ K ⊆ region O s ∧
      ∀ x ∈ K, product s x = 1 := by
  classical
  let F := closure O \ O
  have hf : IsCompact F := hb.diff ho
  choose q hq hq' using fun z : F => separate ho hc hk hne hs z.property.2
  let U := fun z : F => {x | (q z).height x < 0}
  have hu (z) : IsOpen (U z) := isOpen_lt (q z).height_cont continuous_const
  have hsub : F ⊆ ⋃ z, U z := fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,hq _⟩
  obtain ⟨a,ha⟩ := hf.elim_finite_subcover U hu hsub
  have hinside (x) (hx : x ∈ K) (p) (hp : p ∈ a.image q) : 1 ≤ p.height x := by
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hp
    exact hq' _ x hx
  refine ⟨a.image q,?_,fun x hx => ⟨hs hx,fun p hp => zero_lt_one.trans_le (hinside x hx p hp)⟩,
    fun x hx => Finset.prod_eq_one (fun p hp => p.eq_one (hinside x hx p hp))⟩
  intro x hx
  by_contra hxo
  have hx' : x ∈ closure O := closure_mono (show region O (a.image q) ⊆ O from fun _ hy => hy.1) hx
  obtain ⟨z,hz,hzx⟩ := mem_iUnion₂.mp (ha ⟨hx',hxo⟩)
  have hnn : region O (a.image q) ⊆ {u | 0 ≤ (q z).height u} :=
    fun _ hy => (hy.2 _ (Finset.mem_image_of_mem _ hz)).le
  have hm : 0 ≤ (q z).height x := closure_minimal hnn
    (isClosed_le continuous_const (q z).height_cont) hx
  exact hm.not_gt hzx

end Cut

namespace Interior

variable {g : X → Operator E} {D : X → First X E} {H : X → Second X E}

theorem cuts (h : Interior O O g D H) (s : Finset (Cut X)) :
    ∃ D' H', Interior O (Cut.region O s) (fun x => Cut.product s x • g x) D' H' := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have he : Cut.region O ∅ = O := by ext; simp [Cut.region]
    exact ⟨D,H,by simpa only [he,Cut.product,Finset.prod_empty,one_smul] using h⟩
  | @insert q s hs ih =>
    obtain ⟨D',H',h'⟩ := ih
    have he : Cut.region O (insert q s) = Cut.region O s ∩ {x | 0 < q.height x} := by
      ext x
      simp [Cut.region,and_comm,and_assoc,and_left_comm]
    have hp (x) : Cut.product (insert q s) x • g x = q.factor x • (Cut.product s x • g x) := by
      rw [Cut.product,Finset.prod_insert hs,mul_smul]; rfl
    simp_rw [he,hp]
    exact ⟨_,_,h'.cut q⟩

theorem approximation (h : Interior O O g D H) (hk : IsCompact K)
    (hne : K.Nonempty) (hs : K ⊆ O) :
    ∃ (S : Set X) (f : X → Operator E), K ⊆ S ∧ S ⊆ O ∧ Weight S f ∧
      EqOn f g K ∧ ∀ x, ∃ c ∈ Icc (0:ℝ) 1, f x = c • O.indicator g x := by
  obtain ⟨s,hcl,hks,hp⟩ := Cut.fit h.isOpen h.convex h.compact hk hne hs
  obtain ⟨D',H',h'⟩ := h.cuts s
  refine ⟨_,_,hks,h'.sub,h'.extend hcl,?_,?_⟩
  · intro x hx
    rw [indicator_of_mem (hs hx),hp x hx,one_smul]
  · intro x
    refine ⟨_,Cut.product_bounds s x,?_⟩
    by_cases hx : x ∈ O <;> simp [hx]

theorem exhaust [FiniteDimensional ℝ X] (h : Interior O O g D H) (hk : IsCompact K)
    (hne : K.Nonempty) (hs : K ⊆ O) :
    ∃ (S : ℕ → Set X) (f : ℕ → X → Operator E),
      (∀ i, K ⊆ S i ∧ S i ⊆ O ∧ Weight (S i) (f i)) ∧
      (∀ i x, ∃ c ∈ Icc (0:ℝ) 1, f i x = c • O.indicator g x) ∧
      ∀ x, ∀ᶠ i in atTop, f i x = O.indicator g x := by
  have := h.isOpen.locallyCompactSpace
  let A := fun i => K ∪ Subtype.val '' compactCovering O i
  have ha (i) : IsCompact (A i) := hk.union ((isCompact_compactCovering O i).image
    continuous_subtype_val)
  have has (i) : A i ⊆ O := union_subset hs (by rintro _ ⟨x,_,rfl⟩; exact x.property)
  choose S f hS hS' hw he hc using fun i => h.approximation (ha i) (hne.mono subset_union_left) (has i)
  refine ⟨S,f,fun i => ⟨subset_union_left.trans (hS i),hS' i,hw i⟩,hc,?_⟩
  intro x
  by_cases hx : x ∈ O
  · obtain ⟨j,hj⟩ := exists_mem_compactCovering (⟨x,hx⟩ : O)
    filter_upwards [eventually_ge_atTop j] with i hi
    rw [indicator_of_mem hx]
    exact he i (show x ∈ A i from Or.inr ⟨_,compactCovering_subset O hi hj,rfl⟩)
  · filter_upwards with i
    obtain ⟨c,_,hc'⟩ := hc i x
    simp [hc',hx]

end Interior

end Dar.Prekopa
