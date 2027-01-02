# Gamma phases for arbitrary real shifts

The gamma factors in Arthur, *Intertwining operators and residues I.
Weighted characters*, §3, (3.2)–(3.4), motivate a scalar estimate for the
normalizations in *A stable trace formula I. General expansions*, §3,
(3.14). This module treats the quotient
\[
  \Gamma(a+ix)/\Gamma(a-ix)
\]
along the real \(x\)-axis with any fixed \(a\in\mathbb R\).

`gammaPhase.shifted` applies the gamma recurrence \(n\) times. At each
shift \(b\mapsto b+1\) it extracts the factor
\((b-ix)/(b+ix)\). When \(b=0\), `step` takes the constant value \(-1\)
including at \(x=0\). Theorem `shifted_eq` identifies the result with
the original quotient wherever Lean's \(\Gamma(a+ix)\) is nonzero.
Two shifts ending in the open right half-plane agree everywhere by
removing their common steps and applying this identity at the first
positive endpoint. Thus `regular` can choose any such shift, and
`regular_eq` gives agreement on the nonsingular set.

For measurable, polynomially bounded \(u\) relative to a height map
\(p\), `control` gives `PhaseRay` for
\((s,t)\mapsto\mathrm{regular}(a,u(s)+td)\) with fixed real \(d\).
The proof uses `RayControl.additive` on the rational steps with nonzero
real part, conjugation for their unit norm, and `PhaseRay.gamma` at the
positive endpoint. Applying this result to a single center gives
`norm_regular` and, by translating the ray parameter, `analytic_regular`.
These estimates concern the individual quotient. An identification of a
particular intertwining factor with a product of phases is separate.
