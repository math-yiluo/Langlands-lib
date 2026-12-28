# Functoriality of special comparisons

`specialPairsFunctoriality` proves the three implications of
`SpecialPairsFunctorialityStatement`. The first two use
`specialIdentifies_of_centre` and `specialCanonical_of_inner` from
`IdentifiesProof`. The last one, `specialCompose_of_identifies_canonical`,
assumes `SpecialIdentifiesStatement` and `SpecialCanonicalStatement`.

Let \(y,z\) be the given identifications from \(X\) to \(Y\) and from
\(Y\) to \(Z\), with canonical maps \(C,C'\). The two hypotheses give
a canonical comparison \(C''\) for \(yz\). Choose an alignment, a
correction and an induced transport for each of \(C,C'\) using the
existence clauses of `TorusResolution.Canonical`.

If the two alignments adjust by \(k_1,k_2\), the composite adjusts by
\(k_2(z^{-1}k_1z)\), written in the ambient group. The second
identification takes the middle stable subgroup into the last one.
`StableModel.range_onPoints` therefore supplies the required lift of
\(z^{-1}k_1z\). The ambient alignment equation follows by multiplying
out the two equations. The first alignment acts trivially on points
central in the ambient group, since its ambient formula consists of
conjugations.

`TorusResolution.Alignment.Induces.compose` in `CorrectionComposition`
now supplies a corrected alignment inducing the composite transport.
Its action on degree-zero classes is \(C''\) by canonicity. By
`CoeffComplex.Transport.onH0_comp` and the original two canonicity
conditions it is also \(C'\circ C\). Equality of the maps gives the
required canonicity of `C.trans C'`.
