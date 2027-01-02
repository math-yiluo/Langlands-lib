# Conjugate pairs of rank-one factors

The local normalizing factors in Arthur, *Intertwining operators and
residues I. Weighted characters*, §3, (3.2)–(3.4), involve products of
gamma quotients. This module gives a criterion for using such products
in the comparison of chamber weights following (3.14) in *A stable trace
formula I. General expansions*, §3.

For a height map \(p\), real centers \(u(x)\), and a scalar function
\(f\) on the real line, `ScalarPhase p u f` requires a single function
\(g\) with `PhaseRay` estimates on all rays \(u(x)+td\) of fixed real
slope. Wherever \(f(v)\ne0\), the function \(f\) must be real analytic
and \(g(v)=\overline{f(v)}/f(v)\). Thus the phase estimate can extend
across points where Lean assigns zero to a singular factor.

The proof gives closure under constants, finite products, inverses and
division. An affine substitution changes both the centers and slopes.
For \(f(v)=\Gamma(a+iv)\) with real \(a\), use the reciprocal of the
regularized gamma phase and analyticity of the entire reciprocal gamma
function. For \(f(v)=\exp(vw)\), use
\(\exp(v(\overline w-w))\), separating its values at the centers from
the exponential in the ray parameter. This also treats powers of a
fixed nonzero complex base with affine exponent.

`gammaReal` and `gammaComplex` combine these facts to cover
\[
 \Gamma_{\mathbb R}(s)=\pi^{-s/2}\Gamma(s/2),\qquad
 \Gamma_{\mathbb C}(s)=2(2\pi)^{-s}\Gamma(s),
 \quad s=a+iv .
\]
The centers must be measurable and polynomially bounded relative to \(p\).

`ChamberSplitting.PhaseFactors.of_conjugate` applies the estimates to
opposite factors which locally equal \(c f\) and \(d\overline f\) near
each retained center, where \(c,d\) are nonzero constants and the
center value of \(f\) is nonzero. Continuity gives a neighborhood of
nonvanishing. There the quotient equals \((d/c)g\), as required by
`PhaseFactors`. Identification of the factors of a representation with
these local expressions remains a hypothesis.
