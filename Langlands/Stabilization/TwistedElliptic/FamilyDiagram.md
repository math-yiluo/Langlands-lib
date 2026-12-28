# One rational alignment for an elliptic family

Let \(P_0\) be an auxiliary matrix pairing with a norm marking for the
given quasi-split chart and twisted matrix \(L\)-group. Fix one rational
elliptic point \(p\) of the inner form, a resolution \(R\) at \(p\), and
an `InnerTorusAlignment` of the auxiliary torus with this resolution.
The auxiliary datum can be chosen outside the system of representatives.
Existence of such an alignment is a hypothesis.

`NormMark.indicesFor` constructs the restriction diagram for a second
norm marking whose ambient embedding is compatible with that of \(P_0\).
It uses extension of the auxiliary ambient characters, a reductive
ambient model, the split measure statement, and elliptic measures.
The integral pairing for \(P_0\) supplies regularity of the split
difference, and `MatrixPairing.cartan` supplies both diagonal Cartan
hypotheses. Apply `NormMark.innerIndices` at \(p\), then
`NormMark.transportIndices`. In particular the resolution and the
intermediate group of components of `fixedG B` are the same throughout.

## Conditional trace comparison

`of_matching_of_innerAlignment` applies this construction for every
representative and uses `MatrixPairing.of_matching`. It assumes the
elliptic stabilization statement, connected Tamagawa and elliptic index
statements, inner center duality, the character extension conditions,
and transport of automorphisms for the family. Under the indicated
conditions on the twist, character, representatives, test functions
and matching of translates, it yields averaged matching and
`NormalizedExpansion.Identity`. The latter includes summability and two
equalities. The elliptic trace uses the Kottwitz–Shelstad coefficients,
and the sum of the rational terms uses the Mœglin–Waldspurger coefficients.

`of_matching_of_arithmeticTests` gives a version for a Baire topological
group \(W\). Each `AmbientMarking` gives a norm marking. Given
`PreCharacterStatement` and functoriality of each pre-index for its
self-comparisons, the arithmetic tests at one level for each
representative give `CharacterComparison` by
`characterComparison_of_tests`. Then `transports` supplies the required
transport of automorphisms. This is a reduction to the indicated inputs,
including stabilization in the original measure normalization.
