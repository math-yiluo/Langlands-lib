# Ellipticity and transport on the endoscopic central form

These are intermediate statements for `EndoscopicOrbitalStatement`. Their
motivation is the use of a stable orbital integral with trivial character in
Labesse, *Stable twisted trace formula: elliptic terms* (2004), §V.4, p. 528,
with the signed orbital integral and homogeneous measure of §V.3, p. 526.
The formulation in terms of charts and a homeomorphism of measured spaces
is internal to this development.

All statements use a number field, a quasi-split chart and a twisted inner
form of a connected reductive group as in `EndoscopicOrbitalStatement`.
Write $M$ for the group of an elliptic endoscopic datum and $p$ for a
rational point of its central form.

* `EndoscopicOriginEllipticStatement` concerns a point linked to the conorm
  of an admissible triple. For every rational automorphism $\varphi$ of $M$
  acting on geometric points by conjugation by $p$, it requires ellipticity
  of $1$ for $\varphi$. Indeed the chart $g\mapsto gp$ sends $1$ to $p$
  and identifies twisted conjugation at $1$ with conjugation at $p$.
  Construction of the automorphism and split regularity are separate issues.
* `EndoscopicStableTransportStatement` concerns any stably conjugate pair
  $p,q$ equipped with orbital data $m,n$, respectively. It asks for a
  homeomorphism from the coset space at $1$ in the first chart to that in
  the second. The topologies and measures come from $m,n$, with the Borel
  measurable spaces. The map must preserve the normalized measures, the
  global sign at every coset and the adelic endpoint after applying the
  respective charts. This is a sufficient geometric comparison for equality
  of orbital integrals. At trivial character the sign remains in the
  integrand, and the endpoint determines the argument of the test function.
  No link hypothesis is imposed here.
* `EndoscopicOrbitalReductionStatement` asserts that `KappaOrbitalStatement`,
  `HomogeneousMeasureStatement` and these two comparisons together imply
  `EndoscopicOrbitalStatement`. The change of variables applies to the
  original function and to its average. Convergence for the average is a
  separate conclusion of the reduction, for which the general statements
  supply properness and measure regularity.

This file states the reduction and its two geometric inputs.
