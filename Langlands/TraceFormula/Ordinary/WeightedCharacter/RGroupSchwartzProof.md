# Extending the twisted trace to central Schwartz functions

`Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup.schwartz` proves
`RGroup.SchwartzStatement`. The argument constructs
the distribution one compact open level at a time. At level \(K\) only the
matrix coefficients of the finite-dimensional space \(H^K\) enter the trace.

Let \(F\) be a compact lift of a test \(f\) of level \(K\), and write
\(A_F x=\int_G F(g)\rho(g)x\,d\mu(g)\) for its integrated operator.
For \(k\in K\), the left translate \(F(k^{-1}\,\cdot)\)
still projects to \(f\), by centrality and left \(K\)-invariance.
`RGroup.integrated` gives equality of the integrated operators of these
two lifts. Left invariance of Haar measure identifies the translated
operator with \(\rho(k)A_F\). Thus \(A_F\) has image in \(H^K\), as does
\(R(r)A_F\) since the intertwiner commutes with \(K\).

By finite compression and the diagonal formula for the operator trace,
it suffices to sum the diagonal entries on an orthonormal basis of \(H^K\).
For a basis vector \(x\), both \(x\) and \(R(r)x\) are fixed by \(K\).
The coefficient
\[
  g\longmapsto \langle x,\rho(g)R(r)x\rangle
\]
has central character \(\zeta\) and satisfies the assumed bound by a
multiple of \(\Xi\). `centralCoefficient` gives a continuous pairing
with central Schwartz tests. On a lift, moving the intertwiner through
the integral and using commutation identifies its value with the required
diagonal entry. Summing and restricting to level \(K\) gives `level_trace`.

For a continuous equivariant function of compact support modulo \(C\),
`centralLiftDensity` supplies a lift. Use a chosen lift to prescribe the
trace on these functions. The level formula works for every lift, so these
values meet the hypotheses of `centralSchwartzExtension`. Conversely, if
a Schwartz test is projected from \(F\), its nonzero values occur only in
\(C\,\mathrm{tsupport}(F)\), since a nonzero fiber integral has a nonzero
integrand somewhere. Local constancy makes its support closed. It therefore
lies among the tests with prescribed trace, and the same level formula
compares the chosen lift to \(F\). This yields the assertion for all
projected tests: trace class of \(R(r)A_F\) and the trace formula come
from `level_trace` applied to \(F\) itself. For uniqueness, a functional
with the asserted property agrees with the prescribed values on the chosen
lifts, so the uniqueness part of `centralSchwartzExtension` identifies it
with the constructed one.
