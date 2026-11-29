# Spherical trace comparison on the cuspidal spaces

`CuspidalSphericalTraceComparisonStatement.{u, v, w}` is an implication of
the form

```
GeneralLinearCuspidalLocalComponentTraceStatement →
WeilGeneralLinearCuspidalSummandRealizationStatement →
WeilGeneralLinearCuspidalLocalTwistedTraceStatement → …
```

The three hypotheses are propositions of the Library about cuspidal
summands: the local trace factor of a summand for `GL_n`, the realization
of a summand for the Weil restriction, and its local twisted trace factor.
This module proves none of them; the second is the Library theorem
`weilGeneralLinearCuspidalSummandRealization`. The theorem
`cuspidalSphericalTraceComparison` proves the implication. The number
fields `K` and `L` are assumed to have compact adele quotients
(`CompactSpace (AdeleQuotient K)`), which the Library proves for every
number field as `compactSpace_adeleQuotient`; `L` is a finite-dimensional
`K`-algebra and `σ_K` a `K`-algebra automorphism of `L`.

## Statement

`CuspidalSphericalTraceComparisonStatement` concerns \(G=GL_{r+1}\)
over a number field \(K\) and its Weil restriction \(W\) from \(L\) to \(K\).
It uses the full almost-everywhere cuspidal submodules of the two adelic
quotient \(L^2\) spaces. The central split tori have injective character
restriction with finite-index image. The Haar measures on the norm-one
subgroups are assumed right invariant, and the measures on the full groups
are inversion-invariant Haar measures with the indicated archimedean and
finite product decompositions.

Let \(T_W\) and \(T_G\) integrate an archimedean compactly supported
continuous function times a normalized compact open subgroup indicator.
The archimedean functions satisfy \(f(a^{-1})=\overline{f(a)}\).
Both smoothing operators are assumed trace class. On the Weil side the
adelic Galois automorphism preserves the Haar measure and smoothing
weight. It preserves the positive rational subgroup, and the inverse
of its quotient automorphism preserves the quotient measure, giving
the operator \(J\) used in the comparison.

Two properties of the upper cuspidal space are hypotheses of the
statement: compactness of the integrated action on it of every continuous
compactly supported function on the adelic group that is integrable for
Haar measure (the private definition `HasCompactCuspidalAction`), and
multiplicity one, in the form that two irreducible
closed summands related by an isometric equivalence commuting with the
right action are equal.

The local data are a prime \(p\), \(p\)-adic fields \(F\) and \(E\)
(`PadicField p`) with \(E\) an \(F\)-algebra, an \(F\)-algebra automorphism
\(\sigma\) of \(E\) with `IsCyclicAlgebra σ l`, and equal ramification
indices of \(E\) and \(F\). The isomorphism of the upper completed
algebra with \(E\) carries \(\mathrm{id}\otimes\sigma_K\) to \(\sigma\).

The test family consists of regular elementary pairs indexed by strict
weights and spherical pairs \((\phi,b\phi)\), with \(b\) a Satake base
change homomorphism. Bicontinuous field isomorphisms identify the
distinguished completions with \(F\) and \(E\). On the upper side the
finite test is right invariant under the chosen level and factors into
its distinguished local test times a common complement invariant under
right multiplication at that place. On the lower side it is the
explicit place tensor with fixed other factors, and all its factors
are right invariant under their levels. Write \(A(x)\) for the
compression to the upper cuspidal space of the integrated test followed
in operator order by \(J\), so \(J\) acts first on a vector. Write \(A'(x)\)
for the lower cuspidal integrated test. Equality of
\(\operatorname{tr}(A(x)T_W^{k+1})\) and
\(d\,\operatorname{tr}(A'(x)T_G^{k+1})\) for all elementary indices \(x\)
and \(k\geq 0\), with one scalar \(d\), implies the corresponding
equality for every spherical index with exponent one.

## Proof

`cuspidalSphericalTraceComparison` obtains Hilbert sums of irreducible
closed summands from `groupSchemeFullAEL2CuspidalDecomposition`. It uses
`generalLinearFullAEL2CuspidalCompactness` on the lower side and
compactness of all compactly supported continuous cuspidal integrated
actions as an explicit hypothesis on the Weil side. Each summand is
preserved by the ordinary integrated actions. Inversion invariance
and the star identity for the weight give symmetry of the smoothing
operators by `integratedIsometricAction_isSymmetric`.

`cuspidalTwistIsometry` restricts \(J\) to the upper cuspidal space.
`hilbertSumTwistPermutation` uses multiplicity one for the upper
irreducible summands, supplied as a hypothesis, to obtain their
permutation by that isometry. The compression defining \(A(x)\) is
the product of the cuspidal integrated action and the cuspidal
isometry by `subtypeL_comp_adelicSmoothingAction`. Every power of
\(T_W\) preserves each summand. On a moved summand the product
\(A(x)T_W^{k+1}\) takes values in the distinct, orthogonal image
summand, so its diagonal compression is zero.

For the fixed summands `weilTensorSmoothingMoments` gives factored
twisted traces. Its two inputs, Weil cuspidal summand realization and
the Weil local twisted trace statement, are premises. On the lower
side `generalLinearTensorSmoothingMoments` uses the proved
`generalLinearCuspidalSummandRealization` and the assumed
`GeneralLinearCuspidalLocalComponentTraceStatement` to give factored
ordinary traces. The two factorizations and the zero compressions
supply the summand hypotheses of `sphericalTraceComparisonFromSmoothing`.
Its local character inputs are `regularElementaryJacquetTrace`,
`unramifiedWeylJacquetSupport`, and
`unramifiedGenericSigmaNormalization`. Applying that theorem to the
given elementary moment equalities proves the spherical trace identity.

The proof implements the separation and replacement step of the global
method in Arthur–Clozel (1989), Chapter 1, §4, printed pp. 43–45, with
the regular elementary tests of Henniart–Lemaire (2011), I.4–I.6.
The Library formulation uses compact smoothing operators and
Hilbert sums to express the finite spectral comparisons.
