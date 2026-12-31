# Rational components of an admissible triple

`endoscopicIndex` proves [EndoscopicIndexStatement](EndoscopicIndex.md), the
component comparisons used in Labesse, *Stable twisted trace formula: elliptic
terms* (2004), Proposition IV.3.5 and Corollary IV.3.6, pp. 519–520.

For an admissible triple write $W$ for `autAt c`, $H$ for `innerAt` and
$K$ for `centralAt`, where $c$ is the conorm. A representative in the stable
centralizer acts on the marked torus through the endoscopic Weyl group by
`endoscopicWeyl`. This gives $K\le H$.

The proof applies [`endoscopicIndex_of_inputs`](EndoscopicIndexReduction.md).
The key input `AdmissibleTriple.centralWeylCriterion` has two uses. For a
normalizer fixing the special point by twisted conjugation, it detects
membership in the stable centralizer by the induced action on the coinvariant
torus. Applied to discrepancies via `weylComparison_of_central`, it gives
the descent comparison for the special pair. Applied to a quotient of
representatives, it detects equality of their component classes.

* For $W/K$, `pair_components` uses `ambientTori` and `specialIndex` to
  choose normalizer representatives in the classes fixing the special pair.
  The transport laws `specialPairs`, `endoscopicTransport` and
  `transportNaturality`, together with `endoscopicRestriction` and
  `preCharacter`, identify the character condition on these representatives.
  The resulting bijection has target `U.pair.base.Fix U.pair.character`.
* For $H/K$, `inner_components` uses `AdmissibleTriple.markedTorus` to
  adjust a centralizer representative by the stable centralizer of the
  endoscopic point $p$. The condition on its Galois discrepancies then
  expresses rationality of its component. This gives the bijection with
  `U.A.Components U.point.val`.

Finally, [component transport](EndoscopicComponentTransport.md) takes a
representative $y$ to $x^{-1}yx$ for a stable conjugator $x$, or to $e(y)$
for a group isomorphism $e$ over the base field. Both maps carry stable
centralizers onto the corresponding stable centralizers. In the first case
the extra Galois discrepancies of $x$ lie in the stable centralizer, which
$y$ normalizes. In the second case $e$ commutes with Galois. Thus both maps
preserve the rationality condition in both directions and induce bijections.
