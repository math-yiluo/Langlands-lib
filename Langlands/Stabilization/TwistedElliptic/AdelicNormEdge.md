# Adelic norm pairs for an alignment

`TorusResolution.Alignment.Correction.NormPair` specializes the norm
criterion of `TransportNormEdge` to the last tori of an alignment. It is
an intermediate condition for proving the topological assertion in the
rational comparison of Labesse IV.2.1.

Write \(R,S\) for the resolutions, \(c\) for the geometric isomorphism
between their last tori, and \(B\) for the correction. The two adelic
points must extend to the products of the same finite list of Galois
translates of a geometric adelic point \(z\) and of \(c(z)\),
respectively. After left multiplication of the list by \(\sigma\), one
permutation must recover the values of the action on \(z\), of the
morphisms \(B.V\), and of \(B.W\) in its second argument for every first
argument.

The edge class of an adelic point has a cycle representative with first
two entries trivial and third entry the projection of its extension.
For `Induces.normEdge`, project both products to classes and use the
defining equations of `Induces` for \(c,V,W\). In the \(W\) equation
one also applies the action of the first argument to the permuted
translates of \(z\). This gives precisely the reindexing required by
`CoeffComplex.Transport.NormEdge`.

`Induces.continuous_open_of_normPair` composes a given pair of continuous
open maps through the identities with the class edge maps. These are
continuous and open by `EndoscopicCharacterTopology`. The resulting
family of edge classes satisfies the topological criterion of
`TransportNormEdge`. The construction of such a family is a separate
geometric question.
