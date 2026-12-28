# Ellipticity of a rational prenorm

`rationalElliptic_of_transfer` reduces `RationalEllipticStatement` to
transport of central split tori and split components under geometric
isomorphisms with inner Galois discrepancy. Each transport hypothesis
keeps the source torus and requires equality of the transported
inclusion with the given one after base change and composition with
the isomorphism.

`rationalElliptic` supplies both hypotheses from
`InnerComparison.centralSplitTorus` and `InnerComparison.splitComponent`
in `SpecialCentralDescent`, reversing the equality of the inclusions.

For the prenorm data take \(e=\operatorname{Int}(w)\psi\). By
`RationalPrenormData.translatedComparison` it gives an inner comparison
of pairs. The inclusion of the rational stable centralizer is closed,
so `InnerComparison.subgroupIso` gives the corresponding geometric
isomorphism \(f\) of stable centralizers with inner discrepancy.
The square of the two inclusions commutes.

Suppose the rational point is elliptic. Transport its witnessing split
component of the stable subgroup by \(f\). The lemma `comp_square`
shows that the two ambient images correspond by \(e\). Apply
`TwistedSplitTransport.transport` to these images. For its hypotheses,
use central split torus transport for \(e\) and \(e^{-1}\), and
`TwistedSplitTransport.fixed_iff` for the translated isomorphism.
This makes the transported split component a witness for ellipticity
of the descended model.

Conversely, invert both sides of the commuting square and transport
the model's witness by \(f^{-1}\). The inner discrepancies for the
inverses follow from `InnerComparison.reverse_discrepancy`. In this
direction the equivalence of fixedness is used in reverse after
cancelling \(e^{-1}\) with \(e\). Quasi-semisimplicity of the rational
point is already part of `RationalPrenormData`. Together this gives
the two clauses of rational ellipticity.
