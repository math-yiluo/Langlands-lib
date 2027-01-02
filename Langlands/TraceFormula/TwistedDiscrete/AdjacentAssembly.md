# Derivative of the full global family

In §5.2, pp. 188–189, Finis, Lapid and Müller separate the standard operator
into a scalar $n$ and a tensor product $N$ of normalized local operators,
with the identity on the multiplicity space. The formulas there use source
$P$ and target $Q$. Apply the factorization with source and target chosen for
the operator in question, using its own coroot coordinate and normalizing
factor. Proposition 1 (3.1), p. 183, uses source $Q$ and target $P$.

## Scalar and normalized factors

For labels $j$ and heights $D_j$, `Adjacent.ScalarControl D n` requires
analyticity and modulus one of each $n_j$ at all imaginary points.
For some natural $N,b$ and real $B\ge0$, uniformly in $j$,
$$
  (1+|t|)^{-N}|n'_j(it)/n_j(it)|
$$
is Lebesgue integrable with integral at most $BD_j^b$. This is the form
needed from the scalar estimate quoted on p. 189 after comparing its height
with the block height. It concerns no operator derivative.

`Adjacent.HasExpansion w B L n Φ` encodes the matrix expansion
$$
  \Phi(it)= n(it)\sum_{a=1}^r \Big(\prod_{i=1}^p f_{ai}(it)\Big) A_a
  \quad\text{for almost every } t\in\mathbb R.
$$
The $A_a$ are constant maps of norm at most one between the block spaces,
$r\le L$, and each $f_{ai}$ is an `Adjacent.Entry` with argument $w_i$.
The presentation degree is at most $B$ in the finite-place case and $L$
in the archimedean case. `Adjacent.NormalizedFamily D n Φ` requires a
single finite list $w$ and choices $B>0$, $b\in\mathbb N$ working with
$L_j=BD_j^b$ for every block.

The motivation is to pass to a smaller product level, retain all infinite
and bad finite places and omit the spherical identities outside this fixed
set. In orthonormal bases expand the remaining local matrices. Tensoring
matrix units with the identity on the multiplicity space, transporting by
isometries and compressing back to the original level gives contractions.
This keeps multiplicities out of the count of terms. The polynomial count
and degrees are separate requirements motivated by the dimension estimates
on pp. 189–190 and Lemma 2 on pp. 190–191. The predicates describe the
resulting data and do not construct the normalization or the local models.

## Estimate

`AdjacentAssemblyStatement` takes $D_j\ge 1$, finite-dimensional normed
complex blocks and families $\Phi_j$ analytic at each imaginary point.
Under the two uniform requirements above, it asserts existence of natural
$N',b'$ and $B'\ge0$ independent of $j$ such that
$$
  \int_{\mathbb R}\frac{\|\Phi'_j(it)\|}{(1+|t|)^{N'}}\,dt\le B'D_j^{b'},
$$
with integrability included. This is the norm of the derivative of the full
family. The source uses unitarity to pass to logarithmic derivatives. A
direct product rule suffices here. Indeed the analytic representatives in
the expansion are continuous on the axis, so equality almost everywhere
gives equality there and determines the complex derivatives. Each term
contributes at most the scalar logarithmic speed plus the sum of its local
speeds. The local speeds have uniform unit-interval bounds linear in the
degrees by the estimate formulated in `AdjacentVariationStatement`.
`AdjacentIntervalsStatement` with growth exponent zero explains why the
power two suffices for these local contributions. One can take the larger
of this power and the scalar weight exponent, absorbing the term count
and degree bounds into a polynomial in $D_j$.

This is an internal implication for the one-variable bound used in
Müller and Wakatsuki, Theorem 11.1, pp. 15–16. The sources are
`finis-lapid-muller-2011-spectral-absolute`, PDF SHA-256
`86271ace3fa54466817c3e6cc993a5a0b0dc8f287de5b69bda5832c9cb613746`,
and `muller-wakatsuki-2607-18870-v3`, PDF SHA-256
`4394d09801144080ef2b3fd373731d6f7728082672b7713cbd7a8b56ed317f6a`.
