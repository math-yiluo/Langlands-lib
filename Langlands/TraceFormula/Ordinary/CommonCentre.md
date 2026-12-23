# The common norm-one centre of the Levi subgroups

Arthur, *A stable trace formula I. General expansions and asymptotic
formulae*, §3, pp. 46–47, uses the central character of each inducing
representation on the central elements translating the ambient test.
This module constructs the map in `CentralRestriction` from the common
adelic centre in `LeviInputs`. It assumes that the subgroup used in the
ambient central quotient consists of principal points.

## Comparison of kernels

`CentralRestriction.ofCentre` starts with a bicontinuous multiplicative
identification of the two adelic central subgroups which preserves and
reflects rationality and matches the chosen characters. Restrict this
map to the ambient norm-one kernel. The quotient by its specified
subgroup has invariant probability measure, so `CentralHeight.toKernel`
puts the image in the norm-one kernel of the discrete component. For
the inverse identification, the discrete component supplies the
invariant probability measure modulo its principal subgroup. The same
argument gives a right inverse on the kernels. This proves surjectivity
without any comparison of the two quotient measures. `ofCentre_val`
identifies the result on the underlying adelic points.

## Levi inclusions

`LeviInputs.closed_inclusion` uses the presentation of a semistandard
Levi by its parabolic and closed Levi factor. Their composite is a
closed immersion, and the representing inclusion of the same subgroup
functor is therefore closed. By `rational_inclusion`, membership in the
principal subgroup can be tested after applying this inclusion. For the
reverse direction a rational point in the adelic image lifts to a rational
point by `rational_mem_adelicPoints_range_iff`, and the adelic embedding
identifies the lift with the given point.

`centreEquiv` identifies the central subgroups through their common image.
Both adelic embeddings are continuous, so the identification is continuous
in both directions. Testing rationality in the original group gives the
required equivalence, and both characters come from the common one.
`LeviInputs.restriction` applies the kernel comparison to a discrete
component with the prescribed central datum. `GlobalLabels.centralRestriction`
specializes it to the labelled components. If $M\le N$,
`map_centralRestriction` proves that the resulting point of $M(\mathbb A)^1$
maps to the original point of $N(\mathbb A)^1$ under the inclusion
`LeviInputs.between`.
