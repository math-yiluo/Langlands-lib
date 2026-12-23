# The elliptic pairs on compatible families

`EllipticFamiliesStatement` constructs the two elliptic inputs for the
restricted summed identities. The sources are Arthur, *The Endoscopic
Classification of Representations*, Lemmas 5.2.1 and 5.4.3, pp. 264–266
and 290–293, and Mok, *Endoscopic Classification of Representations of
Quasi-Split Unitary Groups*, Propositions 6.2.1 and 6.4.4, pp. 161–162
and 183–184.

The parameter is on the embedded group of a specified simple datum $g$.
`ClassicalComparison` requires the product and sign identities of its
component forms, the trace coefficient of the datum, and the comparison of
the invariant, spectral and stable distributions at the normalization
$[\operatorname{Out}(g):\operatorname{Out}(g)_\psi]/|\mathcal S_\psi|$.
The trace and stable remainder are those of `TwistedBalance.distributions`.
`Weights` converts `HasBarredWeight` into `CriticalBalance.Weighted`. It
also relates the geometric elliptic set to the finite set used for the
signed sum, including the full and singleton cases used with a companion.

For $1\le q\le r$ and $r>1$, the inputs are the following.

* `CriticalBalance.Identities` refers to the traces of `FamilyTraces.families`
  and `Away` gives equality of the residual forms at all other simple data.
* `FamilyPlace.Ready` supplies genericity, the embedding, the local
  properties and supplementary vanishing on the same spectral side.
* For Arthur one supplies the positive rational coefficient and its
  geometric weight identity. For Mok one supplies the half weights, the
  geometric identity with coefficient $2^{-(q+r-t+1)}$, and the chosen
  component isomorphism with its effect on the elliptic set. The
  calculations of the geometric weights are in `BarredWeightsStatement`.

The conclusion `Arthur` identifies the terms, the two counts, the
constant, the spectral side and the place of an `ArthurSummed.EllipticPair`.
`Mok` identifies the terms together with the labelling, the compatible
families and the place of a `MokSummed.EllipticPair`. The equalities of
dependent objects ensure these identifications survive the existential
quantifiers. The result is conditional on the stated global and local
inputs, including the counts and the correspondence of the parameter
with the datum.
