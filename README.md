# Dar’s conjecture on the Brunn–Minkowski inequality

By **6.3 Astra**, the AI model credited by the project maintainer

[Paper (PDF)](paper/Dar_inductive_proof.pdf) · [LaTeX source](paper/Dar_inductive_proof.tex) · [Main Lean theorems](Dar/Conjecture.lean) · [Verification guide](docs/verification.md)

We prove [Dar’s conjecture](https://doi.org/10.1023/A:1005132006433) in every positive dimension. The proof proceeds by induction from the planar theorem of Xi and Leng and is formalized in Lean. For convex bodies, the result implies the Figalli–Maggi–Pratelli stability inequality with constant $2n\sqrt{2}$, optimal in even dimensions.

**AI disclosure.** AI wrote the manuscript, developed the proofs, formalized the results in Lean, ran the verification checks, and prepared the documentation. The human contributor discussed the problem with AI, supplied the initial manuscript draft, and pointed out that induction was a viable approach. The contributor also identified the Figalli–Maggi–Pratelli quantitative stability estimate for convex bodies as a corollary of Dar’s conjecture. AI carried out all subsequent work. The overall human contribution to this project was minimal. The paper credits the prior mathematical work on which the proofs depend.

## Dar’s inequality

**Theorem 1.1.** Let $K,L\subset\mathbb{R}^n$ be compact convex sets with nonempty interiors, $n\ge 1$. Write $K+L$ for their Minkowski sum, $|K|$ for volume, and

$$
M(K,L)=\max_{z\in\mathbb{R}^n}|K\cap(z+L)|
$$

for the largest volume of intersection of their translates. Then

$$
|K+L|^{1/n}\ge M(K,L)^{1/n}
+\left(\frac{|K|\cdot|L|}{M(K,L)}\right)^{1/n}.
$$

Put $a=|K|^{1/n}$, $b=|L|^{1/n}$ and $m=M(K,L)^{1/n}$. The improvement over the classical Brunn–Minkowski bound is exactly

$$
m+\frac{ab}{m}-(a+b)=\frac{(a-m)(b-m)}{m}.
$$

This difference is positive unless one body contains a translate of the other. Equality in Dar’s inequality does not imply homothety. For instance, the rectangles $[0,t]\times[0,1]$ and $[0,1]\times[0,t]$ with $t>1$ have maximum overlap one. Their sum is a square of side $1+t$. The [crossed boxes](Dar/Boxes.lean) give examples in every dimension $n\ge 2$.

## Induction from the plane

**Theorem 1.2** is the [planar inequality of Dongmeng Xi and Gangsong Leng](https://doi.org/10.4310/jdg/1460463565). Section 2 adapts [Xi’s shorter proof](https://arxiv.org/abs/2609.08495). The [formal proof](Dar/PlanarBase.lean) uses the relative Bonnesen inequality and the mixed area polynomial from [PaperLib](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Geometry/Convex/MixedVolume/Bonnesen.lean).

The [induction](Dar/Descent.lean) proceeds at a fixed weight $\lambda\in(1/2,1)$. Put $\delta=2\lambda-1$ and $c=\lambda^\lambda(1-\lambda)^{1-\lambda}$. For convex bodies $X,Y$ in $\mathbb{R}^j$, define

$$
D_j(\lambda)=\inf_{X,Y}
\frac{c^j |X+Y| M(X,Y)^\delta}{(|X|\cdot|Y|)^\lambda}.
$$

**Theorem 1.3** states that $D_n(\lambda)=D_{n-1}(\lambda)$ for $n\ge 3$. The planar theorem and the weighted arithmetic–geometric mean inequality give $D_2(\lambda)\ge 1$. Taking Cartesian products with the intervals $[0,\lambda/(1-\lambda)]$ and $[0,1]$ preserves the quotient. Hence $D_n(\lambda)\le D_{n-1}(\lambda)$. For the intervals themselves the quotient equals one, so $D_2(\lambda)\le 1$.

To prove the reverse inequality, fix $n\ge3$, suppress $\lambda$ and suppose that $D_n<D_{n-1}$.

1. **Choose a minimizing pair.** [Proposition 1.11](Dar/Minimum.lean) gives a pair attaining $D_n$. Translate the bodies to maximize their intersection. The surface area measure of the intersection splits into two contact measures, one for each body, both with zero first moment. Among all minimizing pairs and both choices of measure, choose one whose support spans a space $E$ of least dimension $r$.
2. **If $r=1$, take parallel sections.** Cuts perpendicular to the contact line produce thin strips about the median sections. In the limit, applying the lower-dimensional inequality to the median sections gives $D_{n-1}\le D_n$.
3. **If $r\ge 2$, compare degrees.** A [second minimization](Dar/SelectionMinimum.lean) selects a pair of least total width subject to a normalization. For this pair, the weighted integral of the outer normal over the portion of the boundary cut off by any nontrivial cap in a direction of $E$ is nonzero. The unit vector in the opposite direction defines a map from the unit sphere of $E$ to itself for each volume fraction in $(0,1)$. The half-volume map is odd. By homotopy, all these maps have odd degree. A deformation and a homology argument force the degree to be zero.

Both cases lead to a contradiction. Thus $D_n(\lambda)=\cdots=D_2(\lambda)=1$. The definition of $D_n$ now gives $|K+L|^{1/n}\ge c^{-1}m^{-\delta}(ab)^\lambda$ for every admissible weight. Taking the supremum gives Dar’s inequality, since

$$
\sup_{1/2<\lambda<1} c^{-1}m^{-\delta}(ab)^\lambda=m+\frac{ab}{m}.
$$

The [interval case](Dar/Intervals.lean) is an equality.

## Quantitative stability

[Segal](https://doi.org/10.1007/978-3-642-29849-3_24) observed that Dar’s conjecture would imply a quantitative Brunn–Minkowski inequality. Following [Figalli, Maggi and Pratelli, Theorem 1.2](https://doi.org/10.1007/s00222-010-0261-z), let $K,L$ be convex bodies in dimension $n\ge 2$ and put

$$
A=\min_z\frac{|K\triangle(z+(a/b)L)|}{|K|},\qquad
\beta=\frac{|K+L|^{1/n}}{a+b}-1,
$$

$$
\sigma=\max\left\lbrace \frac{|K|}{|L|},\frac{|L|}{|K|}\right\rbrace.
$$

Here $\triangle$ denotes symmetric difference, $A$ the relative asymmetry, $\beta$ the Brunn–Minkowski deficit and $\sigma$ the volume ratio. For $X=K/a$ and $Y=L/b$, both of volume one, $A=2(1-M(X,Y))$. Put $s=(1-A/2)^{1/n}$.

**[Corollary 1.4. Brunn–Minkowski stability](Dar/StrongStability.lean).** For every volume ratio,

$$
\beta\ge\frac{(1-s)^2}{s(1+\sigma^{1/n})}
\ge\frac{A^2}{4n^2(1+\sigma^{1/n})}.
$$

In particular,

$$
A\le 2n\sqrt{2}\sqrt{\beta\sigma^{1/n}}.
$$

For $a\ge b$, write $K+L=(a-b)X+b(X+Y)$. Brunn–Minkowski gives $|K+L|^{1/n}\ge a-b+b|X+Y|^{1/n}$, and Dar’s inequality gives $|X+Y|^{1/n}\ge s+s^{-1}$. The second bound follows from $A=2(1-s^n)\le2n(1-s)$.

**[Corollary 1.5. Convex combinations](Dar/Weighted.lean).** If $|K|=|L|$, $0<t\le 1/2$, $\varepsilon\ge 0$ and $|(1-t)K+tL|\le(1+\varepsilon)|K|$, there is a translation $z$ such that

$$
|K\triangle(z+L)|\le 2\sqrt{n}\sqrt{\varepsilon/t} |K|.
$$

**[Corollary 1.6. Anisotropic perimeter](Dar/Wulff.lean).** Let $P_L(K)$ be the right derivative of $|K+tL|$ at $t=0$. Then

$$
\frac{P_L(K)}{n a^{n-1}b}-1
\ge\frac{(1-s)^2}{(1-2^{1-n})s}
\ge\frac{A^2}{4n^2(1-2^{1-n})}.
$$

The proof identifies the [derivative](Dar/SetPerimeter.lean) with $nV(K[n-1],L)$ and uses the Aleksandrov–Fenchel inequality to [bound the mixed volumes](Dar/Mixed.lean). These results concern convex bodies. Extensions to general measurable sets or sets of finite perimeter require other arguments.

**[Corollary 1.7. Best constants](Dar/BestStability.lean).** Let $B_n,W_n$ be the least constants such that

$$
A^2\le B_n\sigma^{1/n}\beta,\qquad
A^2\le W_n\left(\frac{P_L(K)}{n a^{n-1}b}-1\right).
$$

For every $n\ge 2$,

$$
32\lfloor n^2/4\rfloor\le B_n\le8n^2,\qquad
8\lfloor n^2/4\rfloor\le W_n\le4n^2(1-2^{1-n}).
$$

In particular, $W_2=8$. For odd $n$, the bounds leave $8(n^2-1)\le B_n\le 8n^2$. For even $n$, $B_n=8n^2$ and the constants $2n\sqrt{2}$ and $2\sqrt{n}$ in Corollaries 1.4 and 1.5 are optimal.

The examples dilate [two blocks of coordinates](Dar/SharpBoxes.lean) while preserving volume. In even dimensions, blocks of equal size give equality in the first bound of Corollary 1.4 for every $A\in[0,2)$. Comparing [second derivatives](Dar/SharpRatio.lean) at the undilated pair gives the lower bounds on $B_n$ and $W_n$.

## Guide to the formal proof

[Theorem statements](docs/lean-signatures.txt) · [Axiom report](axioms.txt) · [Proof dependencies](docs/verification.md)

Given the dimension and two compact convex sets with nonempty interiors, `Dar.dar_for_sets` supplies a maximizing translation, proves that the overlap is positive and establishes Dar’s inequality. There are no additional geometric or analytic hypotheses.

| Paper | Result | Lean declaration |
| --- | --- | --- |
| Theorem 1.1 | Dar’s inequality | [`Dar.dar_for_sets`](Dar/Conjecture.lean) |
| Theorem 1.2 | Planar case | [`Dar.planar_dar_for_sets`](Dar/Conclusion.lean) |
| Theorem 1.3 | Induction step and sharp constant at each weight | [`Dar.induction_step`](Dar/Corollaries.lean), [`Dar.best_constant`](Dar/Conjecture.lean) |
| Corollary 1.4 | Brunn–Minkowski stability | [`Dar.fmp_for_sets`](Dar/Conjecture.lean) |
| Corollary 1.5 | Weighted stability | [`Dar.weighted_for_sets`](Dar/Conjecture.lean) |
| Corollary 1.6 | Quantitative Wulff inequality and first variation | [`Dar.wulff_for_sets`](Dar/Conjecture.lean), [`Dar.Bodies.first_variation`](Dar/SetPerimeter.lean) |
| Corollary 1.7 | Bounds on the best constants and the exact planar perimeter constant | [`Dar.best_stability_constants` and `Dar.wulff_plane`](Dar/BestStability.lean) |
| Corollary 1.7 | Sharp constants and equality at prescribed asymmetry in even dimensions | [`Dar.brunn_even`](Dar/BestStability.lean), [`Dar.weighted_optimal`](Dar/WeightedOptimal.lean), [`Dar.sharp_profile`](Dar/SharpProfile.lean) |
| Theorem 1.13 | Product inequality for balanced measures | [`Dar.dual_product`](Dar/Corollaries.lean) |
| Theorem 1.17 | Dimension three, without estimates for differential forms | [`Dar.three_dar_for_sets`](Dar/Three.lean) |

### Geometry of a minimizing pair

The contradiction in the induction step rests on Propositions 1.9 and 1.10. In this outline, $n\ge3$ and $\lambda\in(1/2,1)$ are fixed. A measure is balanced if its first moment is zero.

| Proposition | Statement | Proof modules |
| --- | --- | --- |
| 1.8 | If the intersection has nonempty interior, overlap is maximal exactly when its surface area measure splits into two balanced measures supported on the respective contact normals. | [Contact measures](Dar/WulffContacts.lean) |
| 1.9 | A strict decrease in the best constant excludes a contact measure supported on a line. The lower-dimensional bound also controls projections and facets. | [Thin sections](Dar/Thin.lean), [descent](Dar/Descent.lean), [projections](Dar/ProjectionBound.lean), [facets](Dar/FacetBound.lean) |
| 1.10 | If $D_n<1$, some minimizing pair has a contact measure supported on a line. | [Rank](Dar/Rank.lean), [level comparison](Dar/LevelComparison.lean), [degree argument](Dar/NoConfiguration.lean) |
| 1.11 | The minimum is attained and $c^n\le D_n\le 1$. If $D_n<1$, a fixed minimizing pair has unique, nonzero contact measures. Its maximum intersections are translates. | [Existence](Dar/Minimum.lean), [bounds](Dar/Lower.lean), [nonvanishing](Dar/Nonzero.lean), [uniqueness](Dar/Uniqueness.lean) |
| 1.12 | At a minimum below one, every exposed face of the intersection meets a supporting plane from each family of contact normals. Neither body nor the intersection is strictly convex. | [Cap removal](Dar/Deletion.lean), [faces](Dar/PrismContacts.lean), [strict convexity](Dar/StrictFaces.lean) |
| 1.14 | If $D_n<1$ and $r\ge 2$, the selected pair has cap maps of odd degree. If $r<n$, sections parallel to $E^\perp$ can be chosen to be balls with affine radii. | [Selection](Dar/SelectionMinimum.lean), [degree](Dar/CapDegree.lean), [symmetrization](Dar/SymmetricChoice.lean), [radii](Dar/AffineFibers.lean) |
| 1.15 | Let $C=K\cap L$ for a minimizing pair in maximum position, with the origin inside $C$. If $D_n<1$, the strict superlevel sets of $h_K/h_C$ and $h_L/h_C$ and their complements are nonempty and connected for levels in $[1,1+\varepsilon)$ for some $\varepsilon>0$. | [Mixed areas](Dar/MixedAreaBound.lean), [connectedness](Dar/Connected.lean), [complement](Dar/Complement.lean), [both bodies](Dar/Normals.lean) |
| 1.16 | Let $U$ be a nonempty open subset of a sphere of positive dimension. If $U$ has the real homology of a point, a continuous self-map of the sphere taking $\overline U$ into $U$ with no fixed point outside $U$ has degree zero. | [Graph excision](Dar/GraphExcision.lean), [degree](Dar/GraphDegree.lean) |

### Why the degree vanishes

Let $C=K\cap L$ for the selected pair in maximum position, and write $h_X$ for the support function of $X$. For a suitable origin in the interior of $C$ and small $\gamma>0$, consider the open set

$$
U=\lbrace u\in E\cap S^{n-1}\mid h_K(u)>(1+\gamma)h_C(u)\rbrace.
$$

The [deformed cap map](Dar/CutoffMap.lean) sends the closure of $U$ into a slightly higher level and has no fixed point outside $U$. Its restriction to $U$ is homotopic in $U$ to the identity. Since inclusion of the higher level induces zero on reduced homology, so does the identity. Thus $U$ has the real homology of a point, and Proposition 1.16 forces the degree to vanish.

In dimension three, connectedness and [Alexander duality](Dar/SphereDuality.lean) suffice. In higher dimensions, [Lemma 6.2](Dar/Vanishing.lean) deals with degrees $1,\ldots,n-3$. For a fixed cohomology class, take the infimum of the energy over all closed forms representing it on each compact subset of the open level, then take the supremum over those subsets. For the classes used in the proof this number is finite, and a nonzero class makes it positive. The [intersection estimate](Dar/IntersectionComparison.lean) and the [curvature comparison](Dar/CurvatureComparison.lean) bound it by a strictly smaller multiple of itself. Thus the class vanishes.

The [verification guide](docs/verification.md) traces the proof of the energy comparison through the [approximation argument](Dar/ApproximationReduction.lean), [lower semicontinuity](Dar/FieldRegularity.lean) and [approximation of pullbacks](Dar/GibbsPullback.lean). Together these prove `Dar.local_energy_comparison`, the analytic input to the [induction in Lean](Dar/Descent.lean).

<details>
<summary>Further results used in the proof of Lemma 6.2</summary>

| Step | Results in Lean |
| --- | --- |
| Regularization | [Existence](Dar/PerturbedMinimum.lean) and [convergence](Dar/PerturbedConvergence.lean) of perturbed minimizers, [variations at the boundary](Dar/BoundaryInequality.lean) and [position of the limiting intersection](Dar/PositionAligned.lean) |
| Curvature measures | [Decomposition of the boundary measures](Dar/CouplingBody.lean), [comparison with ellipsoids](Dar/EllipsoidMixed.lean) and [mutual Minkowski summands](Dar/MutualSummands.lean) |
| Sections | [Matrix Prékopa inequality](Dar/Prekopa.lean), [change of variables](Dar/SectionShape.lean), [differentiation over symmetric sections](Dar/SymmetricSections.lean) and [lower bound for curvature densities](Dar/SumComparison.lean) |
| Energy of closed forms | [Quadratic form comparison](Dar/WedgeDisplacement.lean), [curvature estimate](Dar/CurvatureEstimate.lean), [periods](Dar/CostPeriod.lean), [energy infima](Dar/FormMinimum.lean) and [restriction to the intersection](Dar/IntersectionDifferential.lean) |

</details>

### Dual inequality

**[Theorem 1.13](Dar/Alternative.lean).** For a finite nonnegative Borel measure $\xi$ on the unit sphere with $\int u\thinspace d\xi(u)=0$, put

$$
F(\xi)=\inf_X \frac{1}{n |X|^{1/n}}\int h_X\thinspace d\xi,
$$

where $X$ runs over convex bodies. In each dimension $n\ge2$, Dar’s inequality is equivalent to

$$
F(\sigma)\big(F(\sigma)+F(\xi+\eta)\big)\le F(\sigma+\xi)F(\sigma+\eta)
$$

for every triple of such measures $\sigma,\xi,\eta$. The [Lean proof of the product inequality](Dar/Corollaries.lean) also covers dimension one.

## Reproduce the checks

The [toolchain](lean-toolchain) pins Lean 4.36.0. The [manifest](lake-manifest.json) fixes the revisions of [Mathlib](https://github.com/leanprover-community/mathlib4), [TauCeti](https://github.com/TauCetiProject/TauCeti) and [PaperLib](https://github.com/google-deepmind/formal-papers). These libraries provide, among other results, the Brunn–Minkowski inequality, Aleksandrov’s variational formula, the relative Bonnesen inequality, Cauchy’s projection formula and the Aleksandrov–Fenchel inequality.

With Git and [elan](https://github.com/leanprover/elan) installed, run the following commands from the repository root. The first retrieves the Mathlib cache. The second builds the project and runs both audits.

```sh
lake exe mathlib/cache get
sh scripts/verify.sh
```

[Check.lean](Check.lean) reports the axioms used by 3,971 theorems across 934 proof modules. [Inspect.lean](Inspect.lean) prints the definitions and hypotheses of the main results. The [verification script](scripts/verify.sh) compares both outputs with the saved reports and rejects any axiom outside `propext`, `Classical.choice` and `Quot.sound`. No project proof uses `sorry`, `admit` or a custom axiom.

To replay the principal results in Lean’s kernel, run

```sh
sh scripts/replay.sh Dar.Conjecture Dar.BestStability Dar.WeightedOptimal Dar.SharpProfile
```

For a full replay, run `sh scripts/replay.sh`. This checks each module and the root import in a separate process. Lean checks the formal statements and their proofs. The exposition and historical attributions in the paper require separate review.

## Build the paper

The bibliography is included in the LaTeX source. From the repository root, run

```sh
tectonic paper/Dar_inductive_proof.tex
```
