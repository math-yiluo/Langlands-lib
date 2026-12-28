# Localization orders in the twisted elliptic expansion

Over a number field, `MatrixPairing.rationalPairing` constructs the
rational pairing for the given inner form and matrix model. Its
invariant range follows from integral extension off the marked torus
by `MarkedCharacters.extends_of_isMaximalTorus`.

`comparisonWitness_of_shaOrder` uses the two equalities `HasShaOrder`
for \(G\) and the endoscopic group \(H\). Under
`ConnectedTamagawaStatement`, `centreDuality_iff_shaOrder` applies with
the geometric inner isomorphism for \(G\) and the identity for \(H\).
This supplies both centre comparisons for the marked matrix model.
Integral extension for the two maximal tori gives equality of the
marked character ranges and hence the conorm identification. The
remaining inputs to this witness are transport of automorphisms and
the restriction diagram.

For a system \(Q\) of representatives, `of_matching_of_shaOrder` takes
one norm marking with an `InnerTorusAlignment` at a rational elliptic
point. The auxiliary datum may lie outside \(Q\). Each representative
must have a norm marking with compatible ambient embedding. The proof
uses `NormMark.indicesFor` to obtain all the diagrams from this one
alignment, and obtains split regularity from its rational pairing.
It applies `NormalizedExpansion.of_matching` to the witnesses above.
`of_arithmeticTests_of_shaOrder` obtains automorphism transport from
ambient markings, functoriality, the precharacter statement and
character tests at one arithmetic level for each representative.

Both versions assume matching of translates, the requisite test
functions, group and representative hypotheses, elliptic stabilization,
connected Tamagawa normalization, the split measure and elliptic index
statements, and `HasShaOrder` for \(G\) and each \(H\). They give
averaged matching and `NormalizedExpansion.Identity`. In particular
the elliptic trace is the sum of the stable terms with `ksCoefficient`,
while the sum of the point terms uses `mwCoefficient`. The identity
includes summability of the point terms, the terms inside each stable
sum, and each of the two weighted families. The two coefficient
conventions remain distinct.
