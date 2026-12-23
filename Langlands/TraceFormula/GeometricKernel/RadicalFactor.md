# The radical factor of a simultaneous kernel translation

Let \(N\) be a closed subgroup of a locally compact topological group and
let \(a\) normalize \(N\). The complex number `radicalFactor` is the value
of `closedNormalizerCharacter` at \(a\), coerced via the nonnegative reals.
For a regular Haar measure on \(N\), `integral_radicalFactor` gives
\[
  \int_N g(a^{-1}na)\,dn
    = \operatorname{radicalFactor}(a)\int_N g(n)\,dn .
\]
Indeed the pushforward by inverse conjugation is the comap by conjugation.
The comparison of `mulEquivHaarChar` with `closedNormalizerCharacter` for
the identity equivalence on \(N\) identifies its scalar. This argument
works with the total Bochner integral and requires no integrability assumption.

For a row indexed by \(m\), suppose that \(a\) commutes with \(m\),
\(\theta(a)=a\), and \(\omega(a)=1\). Translating both variables on the
left by \(a\) changes the radical variable in `classRow` to \(a^{-1}na\).
The indicator still tests \(m\) and the character in the second variable
is unchanged. This proves `classRow_normalizer` after integration.

`Adelic.radicalFactor_eq` takes \(a\) to be the image of an adelic point
\(p\) of a standard parabolic \(P\) with radical \(N\). A standard
cocharacter realizes both groups in the dynamic parabolic construction,
so the parabolic modulus comparison identifies the factor with the adelic
norm of the adjoint determinant character of \(P\). This is
`halfModulus` evaluated at \(p\) and squared.

`Adelic.kernel_split_mul` combines these identities with `hasSum_classRow`
for a continuous compactly supported test, a transporting based action and
a continuous character trivial on the rational and canonical subgroups.
It assumes that membership of parabolic points in the chosen set is
unchanged by right multiplication by the twisted rational radical lattice.
Under the translation conditions above for every rational Levi element,
the kernel at \((ax,ay)\) is the kernel at \((x,y)\) multiplied by
the square of the half-modulus. This derivation isolates the factor
that must cancel the inverse density in split coordinates.
