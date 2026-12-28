# Finiteness from local holomorphic families

Work in the geometric setting of
`not_orthonormal_of_holomorphicTruncations` in `HolomorphicTruncations`.
In particular, the adelic compact subgroup is maximal, gives the minimal
and all standard Iwasawa decompositions and satisfies positive-torus
compatibility for each Siegel algebraic setup. Use the same closed matrix
embedding of positive size throughout. Fix a norm-one Lie atlas, the
adelic differential commutator identity, a compact open finite adelic
level $L$ and a strictly positive direction $v$.

Let $e_j$ be an orthonormal family in the canonical $L^2$ space satisfying
`VaryingConstantTerms` along $v$. The theorem
`finite_of_finiteTypeRepresentatives` proves that the index type is finite
under the following additional hypothesis. Assign each index a parameter
$x_j$ in a compact subset $C$ of a first-countable complex manifold modeled
on $\mathbb C^s$ (with the Lean `IsManifold` assumption of order one).
`HasFiniteTypeRepresentatives` requires that near every point of $C$ there
is a single growth exponent $R$ and a family of sets $A(x)$ of finite
type in the level $L$ uniform-growth space of exponent $R$. For each $x_j$
in this neighborhood some member of $A(x_j)$ restricts to the canonical
pullback of $e_j$ almost everywhere on the norm-one quotient. These local
representatives need only agree with the constant-term representatives in
this almost-everywhere sense.

## Proof

`hasHolomorphicTruncations_of_samples` treats a sequence with growth
representatives $f_n$ admitting `HasHolomorphicSamples`. All simple root
values on $tv$ eventually exceed the bound in
`exists_uniformGrowthTruncation`. For any such integer $t$, let $B$ be the
resulting continuous linear map to quotient $L^2$. Continuity and rational
invariance of the representatives permit applying the canonical projection
identity. Restricting the truncation to the norm-one subgroup shows that
$Bf_n$ equals the pullback of the projected vector. Pullback preserves inner
products, so the Gram matrix is obtained by applying the continuous linear
tests $f\mapsto\langle Bf_j,Bf\rangle$ to $f_n$. The same sample points
therefore work for every sufficiently large $t$.

If the index type were infinite, choose a sequence of distinct indices and
a subsequence with parameters converging in $C$. Discard an initial segment
to enter the neighborhood of the limit and choose the growth representatives
there. By `IsFiniteTypeOn.hasHolomorphicSamples` a further tail admits
holomorphic samples. The previous argument supplies `HasHolomorphicTruncations`.
The sequence still satisfies the same constant-term bounds and remains
orthonormal, contradicting `not_orthonormal_of_holomorphicTruncations`.
