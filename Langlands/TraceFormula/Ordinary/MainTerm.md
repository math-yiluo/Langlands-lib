# The summand for the ambient group

In Arthur, *The invariant trace formula II. Global theory*, JAMS 1
(1988), §4, pp. 516–517, (4.3), the term $M=G$ in the ordinary case
uses the discrete spectrum and the identity intertwiner. `mainTerm` puts
the right regular representation on the canonical automorphic quotient
into `TraceTerm`, with the group action restricted to $G(\mathbb A)^1$.
The ambient Hilbert space is the full $L^2$ space. Selection in
`TraceTerm` uses only closed irreducible subrepresentations and takes
the closed span of the chosen isotypic parts.

The right action factors through the canonical projection from the full
adelic group to its norm-one subgroup. To see this, pull both actions
back isometrically to the norm-one rational quotient and use
`canonicalNormOnePullback_rightAction`. The projection fixes norm-one
elements. A rational central element acts trivially there because right
multiplication then agrees with left multiplication by a rational point.

`mainTerm.operator_apply` evaluates the integrated action at a compactly
supported continuous test. At an occurring class the coefficient reduces
by `UnitaryModel.multiplicityTrace_refl` to the complex cast of the
`finrank` of the multiplicity space. This equality uses the total trace
and `finrank` conventions. It does not itself assert finiteness of the
multiplicity or trace class of the selected operator.
