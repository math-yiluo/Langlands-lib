# Compactness of the norm-one automorphic quotient of a division algebra

`isCentral_splitTorus_divisionAlgebraUnits` proves centrality of every split
torus homomorphism into the unit group of a finite-dimensional division
algebra. The coefficient elements of the inverse universal unit are
orthogonal idempotents with sum one, by `FiniteAlgebraTorusWeights`.
A division algebra has only the idempotents zero and one, so exactly one
weight occurs. The inverse universal unit is therefore a scalar tensor.
Each affine point is obtained by evaluating the universal point, and
the centrality conclusion for general tests follows by affinization.

`compactSpace_divisionAlgebraNormOneRationalQuotient` chooses a maximal
split torus and applies the first result and `centralSplitCompactQuotient`.
The latter implements the sufficiency direction of the compactness
criterion (C) in Springer's *Reduction theory over global fields*
(1994), §2.1, printed p. 212 (PDF p. 6), with proof in §3.5, printed
p. 215 (PDF p. 9). The registered source
`springer-1994-reduction-global-fields` has SHA-256
`774f5531200db07140b30ffb8f4adce8cf3a3914ca9f38b796f2a2d24ff18496`.
The formal criterion is described in
[AdelicSpringerCentralCompactnessProof.md](../Global/AdelicSpringerCentralCompactnessProof.md).
