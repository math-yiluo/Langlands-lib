# Extending weights from the range of a level test

The weighted traces in Arthur, *A stable trace formula I. General expansions*, §3, pp. 47–49, (3.14)–(3.15), involve the product of a weight and an integrated test action. This construction uses only the values of the weight on the image of that action.

Let $A$ be the action of a fixed test $f$, with finite-dimensional image $Y$, and let $R$ be a complex linear map from a subspace containing $Y$ to the Hilbert space. `WeightedOperators.testCutoff` uses the restriction $j=R|_Y$ composed with orthogonal projection onto $Y$. The result is bounded and has finite rank. It agrees with $R$ on $Y$, and any nonnegative norm bound there passes to the extension because the projection is contractive. `testCutoff_agrees` applies the comparison of `TestAgreement` when the second weight has the prescribed values on the transported image.

The weighted action factors as $jp$ where $p$ is $A$ with codomain restricted to $Y$. Cyclicity through a finite-dimensional space gives
$$
\operatorname{tr}(jp)=\operatorname{tr}(pj)=\sum_i \langle b_i,A(Rb_i)\rangle
$$
for any orthonormal basis $(b_i)$ of $Y$. In particular the test image need not be invariant under $R$.

`SectionFamily.CompactModel.atTest` applies this construction to the lifted level test at a selected discrete label and relative twist. Smoothing puts the image in the inducing sections. The compact sampling and inducing profile bounds of `SectionRank` give finite dimensionality under `FiniteProfiles`. The weight on sections is an input. The construction is pointwise in the twist and makes no assertion of uniform growth or measurable dependence.
