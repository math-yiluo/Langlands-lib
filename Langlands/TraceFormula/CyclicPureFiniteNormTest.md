# Pure finite norm tests detected by an ordinary character

At a finite place `v` of a cyclic extension `L/K`, the upper local algebra is
`K_v ⊗_K L`. The test must be a pure tensor over the actual places `w` of `L`
above `v`. The lemma `exists_pureFiniteTest_of_regular` constructs such a test
concordant with any regularly supported lower test whose orbital integrals
vanish at regular non-norms. `CyclicPureFiniteNormTestStatement` also asks that
the lower test have norm determinants on its support and have nonzero trace
against a given irreducible admissible representation of `GL_n(K_v)`, for
`n > 0`. Its proof `cyclicPureFiniteNormTest` obtains the lower test from
`regularNormTraceNonvanishing` and applies the first lemma.

## Proof of pure tensor transfer

The cyclic product coordinates identify the completed tensor algebra with
`A^(m+1)` for a cyclic field extension `A/K_v`. In these coordinates the
generator shifts the factors and applies the generator of `A/K_v` on the wrap.
The product coordinates carry the upper Haar measure to a product of copies
of one Haar measure on `GL_n(A)`. The condition of vanishing off norms agrees
with the corresponding condition for `A/K_v`. Regular transfer there gives an
upper test `φ`. Its pure tensor with normalized indicators of a common compact
open bi-invariance subgroup in the first `m` positions and `φ` in the last
has fibre integral equal to `φ`. Concordance in the cyclic algebra follows
from `areConcordant_cyclicProduct_of_splitFiberIntegral`.

To pass back to the actual places, the equivalence between the two products
of fields permutes the primitive idempotents and gives one algebra
isomorphism for each factor. These induce homeomorphisms of the general
linear groups and transport the pure tensor to the required array.

## Origin

Arthur–Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the
Trace Formula* (1989), Chapter I, §5, pp. 48–49, use the product of the
components in the reduction of the orbital integrals to a cyclic field
extension. The concordance step here is the Library's
`CyclicProductConcordance` argument for that reduction, using the normalized
indicator tensor and the canonical completions at the places above `v`.
