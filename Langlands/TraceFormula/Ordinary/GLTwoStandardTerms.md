# Ordinary GL₂ with the standard operator at zero

For a number field $F$, take the singleton family `GLTwo.family F` of
`Ordinary.GLTwoTerms`. Suppose `C` gives the geometry of the source and
transported inducing parabolics for this family with identity automorphism
and trivial twists. `GLTwo.realization C` applies `realizedStandardTerms`
through `AtZero.ofGeometry`. Thus the operators are obtained from the
geometry. The construction still needs `C`, including its identification
of the Levi and unipotent images and the parabolic transport.

For any realization, `standardTerms` assembles the proper terms with
adelic Haar before label selection. Write $w$ for the rational permutation
matrix exchanging the two basis vectors. `exchange_transfer` identifies the
transfer on forms with $\phi(g)\mapsto\phi(w^{-1}g)$, including the choice
of representative in the regular class. `exchange_standard` states that
the return map is standard at zero. These follow by applying
`GLTwo.transfer_on_forms` and the standardness field of `AtZero`.
The resulting endomorphism in `AtZero.properTerm` is the return map
composed with the transfer.

`GLTwo.ordinaryFamily C` uses this realization in `AtZero.family`. Write
$M$ for `mainTerm` and $E$ for the exchange term. For each norm-one unitary
class $\pi$, `ordinaryFamily_coefficient` proves

$$a(\pi)=a_M(\pi)+\tfrac14a_E(\pi).$$

Here each term coefficient uses its multiplicity trace, extended by zero
off the classes occurring in that term. For any set $S$ of such classes,
measure finite on compact sets and continuous compactly supported test
$k$, `ordinaryFamily_trace` gives the same combination of compressed
operator traces

$$J_S(k)=J_{M,S}(k)+\tfrac14J_{E,S}(k).$$

Both formulas specialize the finite sums of `Ordinary.WeylFamily` using
`GLTwo.sum_index`. The factor is the Weyl ratio $1/2$ times the inverse
absolute determinant $1/2$ computed in `Ordinary.GLTwo` for the proper
term of Arthur's discrete formula. These are identities for the defined
coefficients and traces. Trace class and convergence of a character
expansion require separate estimates.
