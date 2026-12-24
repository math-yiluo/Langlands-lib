# From chamber operators to weights on induced sections

On p. 48 of Arthur, *A Stable Trace Formula I*, §3, the global operator
family factors as an outside scalar times a normalized operator family.
This module derives the resulting splitting of weights on sections
under the corresponding chamberwise hypothesis.

`Operators.self_limit` identifies the weighted value at the original
Levi space with the weak limit of the ordinary chamber sum. Indeed,
induction from a space to itself preserves each parabolic value.
`Operators.inner_split` assumes smooth families of matrix coefficients
for operators $J,T$ and a representative for a scalar family $c$ with
face limits $p$. If $J_Q(\Lambda)y=c_Q(\Lambda)T_Q(\Lambda)y$ for all
chambers near zero, the weighted limit against any $z$ is
$$
\langle z,J_M y\rangle
 = \sum_U p(U)\langle z,T_U y\rangle .
$$
The proof transfers the germ identity to finite sums, uses the smooth
representative and applies `product_induced` and `Operators.inner_induced`.

`SectionFamily.ChamberFactorization` specifies the global and normalized
operators on the selected representations. At almost every twist for
each spherical label, it assumes smooth families of matrix coefficients,
including wall compatibility, and the above germ identity on each vector
fixed by the outside compact. The scalar is `outsideChambers`, built
from the partial $L$-functions defining the Satake coefficient.
`globalWeights` and `localWeights` take the respective weighted values
at the original and intermediate Levi spaces.

Under the height pairing and the bijection between the intermediate
Levis and their spaces, `split` proves equality on outside fixed vectors
of the sum of the local weights times the outside coefficients and the
global weight, almost everywhere in the twist. It uses `ae_representative`,
reindexes the sum through the bijection, identifies projected parameters
with restricted twists, and tests against all vectors $z$.
`agree` puts this equality in the form used to transfer traces and
summability from the section family carrying `globalWeights`. Constructing
the two unweighted families and proving their chamberwise factorization
remain separate representation-theoretic inputs.
