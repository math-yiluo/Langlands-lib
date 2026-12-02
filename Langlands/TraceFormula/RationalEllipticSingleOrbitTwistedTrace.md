# The twisted simple trace formula on a single rationally σ-elliptic orbit

This module specializes the simple twisted trace formula with rational
σ-elliptic support, `generalLinearRationalEllipticTwistedTraceFormula`, to the
case where one rational twisted class carries every contribution. The setting
is the Weil restriction \(W = \mathrm{Res}_{L/K}\mathrm{GL}_n\) for a cyclic
extension \(L/K\) of number fields with generator \(\sigma\) of order \(l\).
\(\Phi\) is the adelic comparison with \(\mathrm{GL}_n(\mathbb{A}_L)\).

## Regular norms and commutative centralizers

`isRegularSemisimple_cyclicNorm_of_isSigmaElliptic`: if \(\delta\) is
σ-elliptic, its norm \(N\delta\) is regular semisimple. By definition
\(g^{-1} N\delta\, g\) is the base change of a regular elliptic element
\(\gamma\) of \(\mathrm{GL}_n(F)\). Such \(\gamma\) is regular semisimple.
Base change preserves separability of the characteristic polynomial
(`isRegularSemisimple_baseChange`), and so does conjugation
(`isRegularSemisimple_conj_iff`).

`twistedCentralizer_commutative_of_isSigmaElliptic`: let \(r\) be a rational
norm-one point with \(\Phi(r)\) equal to a rational σ-elliptic matrix \(a\).
Then the twisted centralizer of \(r\) in the norm-one subgroup is commutative.
The proof follows `generalLinearTwistedRegularCentralizerCommutative`. An
element \(b\) of the twisted centralizer satisfies
\(b^{-1} r\, \theta(b) = r\). Applying the ordered norm
\(z \mapsto z\,\theta(z) \cdots \theta^{l-1}(z)\) and using \(\theta^l = 1\)
shows that \(b\) commutes with the norm of \(r\). By the adelic twist
comparison `generalLinearWeilAdelicTwist`, \(\Phi\) carries the norm of \(r\)
to the rational matrix \(N a\). That matrix is regular semisimple by the
previous lemma. `adelicGL_commute_of_regular_rational_centralizer` then shows
that adelic matrices commuting with \(Na\) commute with each other. The Library
theorem takes regular ellipticity of the norm at one finite place of \(L\);
here regularity comes from σ-ellipticity over \(K\) instead.

## The single-orbit formula

`GeneralLinearRationalEllipticSingleOrbitTwistedTraceStatement` has the
hypotheses of the rational σ-elliptic trace formula: the convolution factors
\(f_1, f_2\), the Hilbert–Schmidt conditions, and vanishing of the radical
integrals of \(f_2\). It also takes a rational point \(r_0\) and geometric
measure data \(d_0\) at \(r_0\). The support hypothesis is the following. Every
rational point \(q\) on whose twisted orbit the positive-torus average
\(f_{\mathrm{One}}\) is nonzero somewhere satisfies two conditions. Its image
\(\Phi(q)\) is a rational σ-elliptic matrix, and \(q\) is rationally twisted
conjugate to \(r_0\). The conclusion has the subgroup and measure preservation
for the twist, integrability of the convolution \(f\), and trace class of its
operator \(X\). It also gives finiteness of the rational centralizer volume
when the orbital value is nonzero, and the identity
\(\operatorname{tr}(X \circ S) = d_0.\mathrm{term}(f_{\mathrm{One}})\) for the
twist operator \(S\).

`generalLinearRationalEllipticSingleOrbitTwistedTrace` proves it. The first
part of the support hypothesis is the hypothesis of
`generalLinearRationalEllipticTwistedTraceFormula`. That theorem gives finitely
many distinct contributing classes \(r_j\), each rationally σ-elliptic, and the
geometric expansion of the trace. The commutativity theorem gives commutative
twisted centralizers at the \(r_j\). The remaining argument applies to a discrete
subgroup of a locally compact group. For each representative,
`nonempty_twistedGeometricMeasures_of_commutative` supplies compatible measure
data. The geometric expansion evaluates on every such family by
`bundledGeometricTraceSum`. The isolation hypothesis then lets
`singleOrbitGeometricTrace` identify the trace with the term of \(r_0\) for the
supplied measures \(d_0\). This is the single-class argument of
`generalLinearSingleOrbitTwistedTrace`, with rational σ-ellipticity supplying
centralizer commutativity.
