# Dar’s conjecture on the Brunn–Minkowski inequality

[Read the paper](paper/Dar_inductive_proof.pdf) · [LaTeX source](paper/Dar_inductive_proof.tex) · [Lean proofs](Dar) · [Verification guide](docs/verification.md)

**Dar’s conjecture holds for every pair of convex bodies in every positive dimension.** The [Lean theorem](Dar/Conjecture.lean) applies to any two compact convex subsets of real coordinate space with nonempty interiors. It supplies a translation attaining their largest intersection and proves Dar’s lower bound for the volume of their sum. Starting from [Xi and Leng’s planar theorem](Dar/PlanarBase.lean), the proof proceeds by [induction on dimension](Dar/Descent.lean). Intervals are treated separately.

For convex bodies, the inequality implies the **Figalli–Maggi–Pratelli stability estimate with constant $2\sqrt{2}\,n$**, optimal in even dimensions. The proof also gives a weighted estimate and a quantitative Wulff inequality. The sharpness statements and bounds on the best constants appear in Corollary 1.7.

**AI disclosure.** The human contributor discussed the problem with AI, supplied the initial manuscript draft, and pointed out that induction from Xi and Leng’s planar theorem was a viable approach. The contributor also identified the Figalli–Maggi–Pratelli quantitative stability estimate for convex bodies as a corollary of Dar’s conjecture. AI carried out all subsequent work. It developed the proofs, wrote and revised the final manuscript, formalized the results in Lean, ran the verification checks, and prepared the documentation. The overall human contribution to this project was minimal. The paper credits the prior mathematical work on which the proofs depend.

## What Lean checks

The [recorded signatures](docs/lean-signatures.txt) give the exact hypotheses. The [axiom report](axioms.txt) covers 3,971 public theorems in 934 proof modules. The final results use only `propext`, `Classical.choice` and `Quot.sound`. No unproved geometric or analytic estimate occurs among their hypotheses.

| Result | Lean declaration |
| --- | --- |
| Dar’s inequality and a maximizing translation, $n\ge 1$ | [`Dar.dar_for_sets`](Dar/Conjecture.lean) |
| Induction step and exact best constant at each weight | [`Dar.induction_step`](Dar/Corollaries.lean) and [`Dar.best_constant`](Dar/Conjecture.lean) |
| Brunn–Minkowski stability for arbitrary volume ratios | [`Dar.fmp_for_sets`](Dar/Conjecture.lean) |
| Weighted stability for equal volumes | [`Dar.weighted_for_sets`](Dar/Conjecture.lean) |
| Quantitative Wulff inequality with the right derivative of volume | [`Dar.wulff_for_sets`](Dar/Conjecture.lean) and [`Dar.Bodies.first_variation`](Dar/SetPerimeter.lean) |
| Bounds for the best constants and exact planar Wulff constant | [`Dar.best_stability_constants` and `Dar.wulff_plane`](Dar/BestStability.lean) |
| Sharp constants and equality at prescribed asymmetry in even dimensions | [`Dar.brunn_even`](Dar/BestStability.lean), [`Dar.weighted_optimal`](Dar/WeightedOptimal.lean) and [`Dar.sharp_profile`](Dar/SharpProfile.lean) |
| Product estimate for three balanced measures | [`Dar.dual_product`](Dar/Corollaries.lean) |

The [verification guide](docs/verification.md) traces the dependencies of the induction. Lean checks the formal statements and proofs. The typeset exposition, historical references and attribution are separate from that check.

## Main inequality

For convex bodies $K,L\subset\mathbb R^n$, let $K+L$ be their Minkowski sum and let

$$
M(K,L)=\max_{z\in\mathbb R^n}|K\cap(z+L)|.
$$

**Theorem 1.1** is the inequality [conjectured by Dar in 1999](https://doi.org/10.1023/A:1005132006433).

$$
|K+L|^{1/n}\ge M(K,L)^{1/n}
+\left(\frac{|K|\,|L|}{M(K,L)}\right)^{1/n}.
$$

With $a=|K|^{1/n}$, $b=|L|^{1/n}$ and $m=M(K,L)^{1/n}$, the improvement over the classical lower bound $a+b$ is exactly $(a-m)(b-m)/m$. This is positive unless one body contains a translate of the other.

Equality can hold for nonhomothetic bodies. Take $K=tF\times H$ and $L=F\times tH$ with $t>1$, where $F$ and $H$ contain the origin and lie in complementary coordinate spaces of positive dimension. Their largest intersection has volume $|F|\,|H|$, and their sum is $(1+t)(F\times H)$.

## Induction from the plane

**Theorem 1.2** is the [planar theorem of Dongmeng Xi and Gangsong Leng](https://doi.org/10.4310/jdg/1460463565). Section 2 adapts [Xi’s shorter proof](https://arxiv.org/abs/2609.08495).

The [formal planar proof](Dar/PlanarBase.lean) uses the relative Bonnesen inequality and the mixed area polynomial from [PaperLib](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Geometry/Convex/MixedVolume/Bonnesen.lean). It handles the inner and outer radii with separate translations and bounds the area of a suitable Minkowski combination by a dilate of the maximal intersection.

Fix $1/2<\lambda<1$, put $\delta=2\lambda-1$ and $c=\lambda^\lambda(1-\lambda)^{1-\lambda}$, and take the infimum over convex bodies in dimension $j$.

$$
D_j(\lambda)=\inf_{X,Y}
\frac{c^j |X+Y|\,M(X,Y)^\delta}{(|X|\,|Y|)^\lambda}.
$$

**Theorem 1.3** is the dimension step $D_n(\lambda)=D_{n-1}(\lambda)$ for $n\ge3$. The planar theorem and the weighted arithmetic–geometric mean inequality give $D_2(\lambda)\ge 1$. The product example gives the reverse inequality, so $D_2(\lambda)=1$. Taking products with intervals of lengths $\lambda/(1-\lambda)$ and $1$ gives $D_n\le D_{n-1}$. To prove the reverse inequality, suppose there is a strict drop and take a minimizing pair.

1. Translate the bodies to maximize the intersection. Split its surface area measure into two balanced contact measures, one for each body. Choose a minimizing pair for which the smaller dimension of the two contact spans is as small as possible.
2. If this dimension is one, parallel cuts produce thin strips about the median sections. Applying the inequality in dimension $n-1$ to their bases gives $D_{n-1}\le D_n$, a contradiction.
3. In higher rank, cutting off caps gives a map between spheres of odd degree. The geometry of the support functions and the comparison of energies force its degree to be zero. This rules out the other case.

Consequently $D_n(\lambda)=D_{n-1}(\lambda)=\cdots=D_2(\lambda)=1$. Taking the supremum of $c^{-1}m^{-\delta}(ab)^\lambda$ over the weights gives $m+ab/m$, exactly the right side of Dar’s inequality.

### Guide to the proof

| Result | Role in the argument | Lean coverage |
| --- | --- | --- |
| Proposition 1.8 | Maximum position is equivalent to a balanced splitting of the surface area measure of the intersection. | [Both directions](Dar/WulffContacts.lean), including the right derivative at a common normal. |
| Proposition 1.9 | A strict decrease of $D_n$ excludes every minimizer with a contact measure supported on a line. | [Optimal slab](Dar/Prism.lean), [window compression](Dar/DivisionWindows.lean), [equal fractions](Dar/Division.lean), [thin sections](Dar/Thin.lean) and [descent](Dar/Descent.lean). The [projection](Dar/ProjectionBound.lean) and [facet](Dar/FacetBound.lean) estimates use the lower-dimensional bound. |
| Proposition 1.10 | If $D_n<1$, a minimizing pair with a contact measure on a line must exist. | [Rank](Dar/Rank.lean), [level comparison](Dar/LevelComparison.lean) and [degree contradiction](Dar/NoConfiguration.lean). The middle degrees use analytic estimates when $n\ge4$. |
| Proposition 1.11 | The infimum is attained and $c^n\le D_n\le 1$. Below one, the contact measures of a fixed minimizing pair are unique and nonzero. Its maximum intersections are translates. | [Attainment](Dar/Minimum.lean), [bounds](Dar/Lower.lean), [nonvanishing](Dar/Nonzero.lean) and [uniqueness](Dar/Uniqueness.lean) in the normalization of Section 3. |
| Proposition 1.12 | Each exposed face of the maximum intersection meets a supporting plane from each family of contact normals. Neither body nor the intersection can be strictly convex at a minimum below one. | [Cap removal](Dar/Deletion.lean), [exposed faces](Dar/PrismContacts.lean) and [strict convexity](Dar/StrictFaces.lean). |
| Theorem 1.13 | The conjecture is equivalent in each dimension to a product estimate for three balanced measures. | [Both directions and the planar estimate](Dar/Alternative.lean). |
| Proposition 1.14 | The cap map of a selected pair has odd degree at every volume fraction. The pair can be chosen with affine radii on the orthogonal fibers. | [Selection](Dar/SelectionMinimum.lean), [nonvanishing](Dar/WidthRigidity.lean), [degree](Dar/CapDegree.lean), [rearrangement](Dar/SymmetricChoice.lean) and [affine radii](Dar/AffineFibers.lean). |
| Proposition 1.15 | For both bodies the strict superlevel set of the support ratio and its complement are connected for all levels sufficiently close to one from above, including one. | [Mixed areas](Dar/MixedAreaBound.lean), [connectedness](Dar/Connected.lean), [the complement](Dar/Complement.lean) and [the joint statement](Dar/Normals.lean). |
| Proposition 1.16 | A sphere map that sends the closure of a nonempty acyclic open set into the set and has no fixed point outside it has degree zero. | [Graph argument](Dar/GraphExcision.lean) and [degree](Dar/GraphDegree.lean) for positive-dimensional spheres. |
| Theorem 1.17 | $D_3(\lambda)=D_2(\lambda)=1$. Dar’s inequality and Corollaries 1.4–1.6 follow in dimension three. | [Unconditional first induction step and stability](Dar/Three.lean). |

### The cap map and its degree

For $n\ge4$, the main additional step is the vanishing of the inclusion maps in Lemma 6.2, proved using Appendices B–K. The [Lean proof](Dar/Vanishing.lean) uses the same two levels of the support ratio.

**Why the first induction step closes.** A strict decrease would produce a cap map of odd degree. We [deform the map](Dar/CutoffMap.lean) so that it moves the closure of a set of normals into the open set and has no fixed point outside it. In dimension three, connectedness and Alexander duality cover every relevant degree. The [open set has trivial reduced homology](Dar/LevelTransfer.lean). Proposition 1.16 forces the degree to vanish, a contradiction.

**Caps and levels.** [Lemma A.1](Dar/SmallCap.lean) gives a uniform estimate for the translations of two complementary pieces. The proof uses a [variation of the smaller piece](Dar/CapPerturb.lean) and a [strict decrease in contact rank](Dar/RankLimit.lean). For the topology of the levels, Lean checks the [end degrees of reduced singular homology](Dar/SphereVanishing.lean), the [deformation of the levels](Dar/LevelRestriction.lean) and the [change of degree under restriction](Dar/Shift.lean).

### Curvature and differential forms

**Surface area comparison.** For a normalized minimizing pair with $C=K\cap L$ and $|C|=1$, [Lemma 4.1](Dar/AreaComparison.lean) gives $S_C\le D_n^{1/\delta} S_K$ and $S_C\le D_n^{1/\delta} S_L$. The [density inequality](Dar/AreaDensity.lean) uses simultaneous approximation of both surface area measures. These results hold without smoothness assumptions.

**Regularity of perturbed minimizers.** In every dimension at least two, Lean proves [existence](Dar/PerturbedMinimum.lean) for positive perturbations and [convergence up to translations](Dar/PerturbedConvergence.lean) to the prescribed minimizing pair. The [Euler equation](Dar/PerturbedArea.lean) gives [surface area comparison](Dar/PerturbedComparison.lean) with a [controlled limiting factor](Dar/PerturbedFactor.lean). Both perturbed bodies [have a ball of positive radius as a Minkowski summand](Dar/PerturbedRolling.lean). The proof compares the Monge–Ampère measures of squared support functions.

**Variations at boundary points.** [Lemma B.3](Dar/BoundaryTransport.lean) localizes Minkowski’s first inequality by cutting the two bodies in the same volume fractions. [Proposition B.4](Dar/BoundaryInequality.lean) then gives a maximum position in which the first variation inequality holds for every admissible triple of tests. The tests can depend on both a point and its outer normal. Lean also proves [uniqueness of the contact measures](Dar/PerturbedUnique.lean), [existence of their lifts](Dar/BoundaryShares.lean) and [existence of a minimizing pair satisfying the boundary inequality](Dar/BoundaryRegular.lean).

**Position of the limiting intersection.** Lean proves that a [common translation](Dar/PositionAligned.lean) aligns both the first body and the intersection in the limit. Reflection determines the transverse part of a possible displacement. A first moment inequality forces its squared length to vanish. The [passage to the limiting levels](Dar/PositionSupports.lean) then uses one comparison constant for all interior origins.

**Boundary measures and curvature.** The [decomposition of Lemma D.1](Dar/CouplingBody.lean) gives probability measures with prescribed means, [supported on the appropriate faces](Dar/CouplingFaces.lean). The [Gauss map](Dar/RayDifferentiable.lean) is differentiable at almost every point of each parallel surface. Lean verifies the [shape operator](Dar/RollingShape.lean), the [contact patch identity](Dar/RollingPatch.lean) and the [integration formula for cones](Dar/ConeIntegral.lean). The [change of variables for a smooth summand](Dar/SummandChange.lean) yields the [area polynomial for addition of an ellipsoid](Dar/EllipsoidArea.lean). The [limit on parallel surfaces](Dar/ParallelLimit.lean) recovers the curvature integral on the part of the second boundary inside the first body.

**Minkowski summands.** In degree $n-2$ the [comparison with an ellipsoid](Dar/EllipsoidMixed.lean) passes to a [disk of codimension two](Dar/EllipsoidDisk.lean). The resulting [perimeter comparison](Dar/DiskOrder.lean) on each plane gives a [summand criterion](Dar/PlanarSummand.lean). For the pairs used here [each body has a positive multiple of the other as a summand](Dar/MutualSummands.lean). Lean proves [monotonicity of the curvature measures under addition](Dar/SummandOrder.lean) and [almost-everywhere relative interior in the exposed face](Dar/FaceInterior.lean).

**Matrix integrals.** The [matrix Prékopa theorem](Dar/Prekopa.lean) compares three integrals on the fibers of a bounded open convex set. Its hypotheses include positivity and the block differential inequality in the interior. The argument uses [one-dimensional integration](Dar/PrekopaLine.lean), [successive projections](Dar/PrekopaProjection.lean) and [an interior approximation](Dar/PrekopaLimit.lean). [The affine case](Dar/PrekopaApplication.lean) applies to exterior powers with log-concave weights. [Projected area](Dar/SectionAreaFormula.lean) and [addition of sections](Dar/SectionAddition.lean) hold on the indicated patches. [The chart argument](Dar/TransverseMean.lean) gives the required comparison from a common integral representation and the midpoint identity for the inverse transverse forms. The [degree-zero case](Dar/ScalarChart.lean) and [facet case](Dar/FacetChart.lean) are proved separately.

**Section densities.** Lean proves the [change of variables for sections](Dar/SectionShape.lean), [smooth dependence on the parameters](Dar/ChartDensity.lean) under a local polynomial representation, and [simultaneous log concavity](Dar/ChartLog.lean). A [countable covering argument](Dar/SiteCover.lean) and [rescaling](Dar/ChartScale.lean) reduce the global comparison to [local integral representations](Dar/ChartAssembly.lean).

**Limits of sections.** Lean proves [differentiation over symmetric sections](Dar/SymmetricSections.lean), [normalization with a prescribed horizontal scale](Dar/SectionProfile.lean) and [convergence of horizontal Hessians in the rescaled variables](Dar/SectionFirstMoment.lean). The [mixed derivative estimate](Dar/MixedLocalized.lean) gives convergence in $L^{3/2}$ for compactly supported functions with Lipschitz continuous gradients under the stated moment bounds. The [Cauchy estimate](Dar/SectionCauchy.lean) gives the required convergence for the rescaled sections. [Matched rows](Dar/GraphMatching.lean) and [subdivision of the parameter segment](Dar/SectionSubdivision.lean) give the [inverse midpoint identity](Dar/GraphSegment.lean). The [common chart theorem](Dar/SumComparison.lean) follows.

**Quadratic forms.** The [two-displacement estimate](Dar/WedgeDisplacement.lean) applies in every exterior degree, including singular operators. [Convexity on a face](Dar/CurvatureHull.lean) yields the conditional bounds [at a contact](Dar/CurvatureFaces.lean) and [on the sum](Dar/CurvatureEstimate.lean). Lean checks [Jensen’s inequality for the geometric mean](Dar/MeanJensen.lean) and the [difference bound for noncommuting operators](Dar/PowerGap.lean) of Lemma E.2. Lean derives the [uniform comparison at contacts](Dar/CurvatureComparison.lean) and the [bound on the entire second boundary](Dar/CurvatureControl.lean) using the [lower estimate for sums](Dar/SumComparison.lean). The comparison extends to [variable fields on compact subsets](Dar/CurvatureEnergy.lean).

**Differential forms.** For the smooth representatives of a period functional, Lean proves [existence of finite tests for classes extending to a neighborhood](Dar/NormalFields.lean) and [control of periods by the energy on a compact subset](Dar/CostPeriod.lean). The [chart calculation](Dar/FormChartFlux.lean), [boundary identity](Dar/FormLevel.lean), [Stokes estimate](Dar/FormStokes.lean) and [variational argument](Dar/FormMinimum.lean) give criteria for monotonicity. [Gluing representatives](Dar/NormalGlue.lean) preserves the infimum on a compact subset. The [differential estimate for the transfer](Dar/IntersectionDifferential.lean) controls the change of normal near the intersection of the two boundaries. The [contribution of the edge](Dar/IntersectionEdge.lean) tends to zero as the parallel radius decreases. The [lower bound under approximation](Dar/FieldRegularity.lean) and the [upper bound in a prescribed period class](Dar/GibbsPullback.lean) complete the argument for nonsmooth bodies.

**Why the higher-dimensional step closes.** Fix a class of closed forms on the open set of normals. Minimize its energy on each compact subset, then take the supremum over compact subsets. A nonzero class would give a positive value. The [intersection estimate](Dar/IntersectionComparison.lean) and the [curvature comparison](Dar/CurvatureComparison.lean) bound this value by a strictly smaller multiple of itself. Thus the class vanishes. The cap map again has degree zero, contradicting its odd degree.

### Selection and duality

**Selection by widths.** The first contact measure bounds the support integral of each test body mapped into the unit ball. The [bound splits additively](Dar/SelectionCost.lean) because the convex hull of two tests is again a test. Minimizing the sum of the widths of the three images forces all three images to stay unchanged under a [pure cut](Dar/PureCut.lean). This is impossible for cuts normal to the contact span. The resulting nonvanishing map is odd at half volume. Its degree stays odd along the continuous family of cuts.

**Dual formulation.** For a finite balanced measure $\xi$ on the unit sphere put $F(\xi)=\inf_X (n |X|^{1/n})^{-1}\int h_X\,d\xi$, with the infimum over convex bodies. Theorem 1.13 identifies the precise inequality equivalent to Dar in the same dimension.

$$
F(\sigma)\big(F(\sigma)+F(\xi+\eta)\big)\le F(\sigma+\xi)F(\sigma+\eta).
$$

The three measures are nonnegative, finite and balanced. The [dual product theorem](Dar/Corollaries.lean) gives this estimate in every positive dimension.

## Quantitative consequences

For convex bodies each of the following estimates follows from Dar’s inequality in the same dimension. In the notation of [Figalli, Maggi and Pratelli, Theorem 1.2](https://doi.org/10.1007/s00222-010-0261-z), put

$$
A=\min_z\frac{|K\triangle(z+(a/b)L)|}{|K|},
\qquad \sigma=\max\left\{\frac{|K|}{|L|},\frac{|L|}{|K|}\right\},
\qquad \beta=\frac{|K+L|^{1/n}}{a+b}-1 .
$$

The normalization matters. For $X=K/a$ and $Y=L/b$, both of volume one, $A=2(1-M(X,Y))$. Write $s=(1-A/2)^{1/n}$.

**[Corollary 1.4 · Brunn–Minkowski stability](Dar/StrongStability.lean).** For all volume ratios,

$$
\beta\ge\frac{(1-s)^2}{s(1+\sigma^{1/n})}
\ge \frac{A^2}{4n^2(1+\sigma^{1/n})},
\qquad
A\le 2\sqrt{2}\,n\sqrt{\beta\,\sigma^{1/n}}.
$$

For $a\ge b$, the identity $K+L=(a-b)X+b(X+Y)$ reduces the proof to the equal-volume Dar inequality and one application of Brunn–Minkowski. [Segal](https://doi.org/10.1007/978-3-642-29849-3_24) had observed the connection with stability.

**[Corollary 1.5 · Convex combinations](Dar/Weighted.lean).** If $|K|=|L|$, $0<t\le1/2$ and $|(1-t)K+tL|\le(1+\varepsilon)|K|$, some translation satisfies

$$
|K\triangle(z+L)|\le 2\sqrt{n}\sqrt{\varepsilon/t}\,|K|.
$$

**[Corollary 1.6 · Anisotropic perimeter](Dar/Wulff.lean).** For $P_L(K)=nV(K[n-1],L)$, the mixed volume expansion and the Aleksandrov–Fenchel inequality give

$$
\frac{P_L(K)}{n a^{n-1}b}-1
\ge\frac{(1-s)^2}{(1-2^{1-n})s}
\ge\frac{A^2}{4n^2(1-2^{1-n})}.
$$

Lean identifies the [right derivative of $|K+tL|$ at zero](Dar/SetPerimeter.lean) with $nV(K[n-1],L)$ and the perimeter ratio with $V(X[n-1],Y)$. The [mixed volume upper bound](Dar/Mixed.lean) follows from Aleksandrov–Fenchel and the volume polynomial. The extensions to arbitrary measurable sets or sets of finite perimeter require other arguments.

**Corollary 1.7 · Best constants.** Let $B_n$ and $W_n$ be the smallest constants bounding $A^2$ by $B_n\,\sigma^{1/n}\beta$ and by $W_n$ times the normalized perimeter deficit, respectively. The paper gives

$$
32\lfloor n^2/4\rfloor\le B_n\le8n^2,
\qquad
8\lfloor n^2/4\rfloor\le W_n\le4n^2(1-2^{1-n}).
$$

In even dimensions, the examples in the paper attain the first bound of Corollary 1.4 at every equal-volume asymmetry $0\le A<2$. They also show that $2\sqrt{2}\,n$ in Corollary 1.4 and $2\sqrt{n}$ in Corollary 1.5 are optimal in these dimensions. For odd $n$, the bounds leave $8(n^2-1)\le B_n\le8n^2$. In the plane, $W_2=8$. Lean computes [the volumes and perimeter of the examples](Dar/SharpBoxes.lean), compares their [second derivatives](Dar/SharpRatio.lean), and proves the [bounds on the least admissible constants](Dar/BestStability.lean).

## Reproduce the Lean checks

The [toolchain](lean-toolchain) pins Lean 4.36.0. The [manifest](lake-manifest.json) fixes the revisions of [Mathlib](https://github.com/leanprover-community/mathlib4), [TauCeti](https://github.com/TauCetiProject/TauCeti) and [PaperLib](https://github.com/google-deepmind/formal-papers). These libraries supply substantial parts of the mathematics, including Brunn–Minkowski, Aleksandrov’s variational formula, the relative Bonnesen inequality, Cauchy’s projection formula and Aleksandrov–Fenchel.

From the repository root, use Git and a Lean installation managed by elan. The first command fetches the Mathlib cache. The second builds the imported modules and runs both audits. The initial build can be large.

```sh
lake exe mathlib/cache get
sh scripts/verify.sh
```

[Check.lean](Check.lean) records the axioms used by each theorem. [Inspect.lean](Inspect.lean) prints the relevant definitions and hypotheses. The script rejects any reported axiom outside `propext`, `Classical.choice` and `Quot.sound`, then compares both outputs with the stored reports. No project proof uses `sorry`, `admit` or a custom axiom.

To replay the main theorems in Lean’s kernel after building, use the first command below. The second replays every project module in a separate process.

```sh
sh scripts/replay.sh Dar.Conjecture Dar.BestStability Dar.WeightedOptimal Dar.SharpProfile
sh scripts/replay.sh
```

To rebuild the 53-page manuscript, run `tectonic paper/Dar_inductive_proof.tex`. The bibliography is included in the source.
