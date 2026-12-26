# The untruncated elliptic class sum

Fix truncation data, a based action preserving the minimal pair and a continuous
circle character trivial on rational points and on the canonical split centre.
Write $\Gamma=G(F)$ inside the adelic group. For a selection $s$,
`Adelic.classSum` is the diagonal sum

$$
\omega(x)\sum_{\delta\in\Gamma\cap s}
  f_1(x^{-1}\delta\theta(x)),
$$

where $f_1$ is `Adelic.average` using the positive centre Haar measure.
`quotientClassSum` evaluates this expression at representatives of the canonical
quotient. `Data.IsEllipticSelection` means that $s$ misses the rational points of
every proper standard parabolic indexed by a subset of the simple-root orbits.
This criterion speaks about the entire selection. It does not assert a
classification of elliptic elements by their centralizers.

For a coarse class or the full set satisfying this criterion and a test in
`tests F G`, `diagonal_elliptic` identifies the modified diagonal with this sum
for every truncation parameter. Each proper parabolic contributes zero by the
indicator in `rationalSum`. At the full index the sign and cone function are
one. The rational parabolic is $\Gamma$ and the radical is trivial, so its
normalized rational quotient has mass one. The outer coset space has a single
element and parabolic kernel invariance removes its representative.

These are direct consequences of the kernel definitions and the full-index
identities for standard parabolics. `quotientClassSum_mk` then follows from
`quotientDiagonal_mk`, proving independence of the representative.
`integrated_elliptic` transfers the integrability in `integrated_polynomial`
to this sum and identifies the integrated class contribution with its integral
against `canonicalMeasure` at every parameter. This conclusion concerns the
integral of the sum. It does not exchange the integral with the rational sum.
