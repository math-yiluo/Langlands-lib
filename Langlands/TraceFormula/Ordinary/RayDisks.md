# Derivative bounds on a family of complex disks

For \(p:X\to Y\) into a normed additive group and functions
\(f_x:\mathbb R\to\mathbb C\), `RayDisks` gives analytic extensions
\(F_x\) on neighborhoods of the closed disks of radii \(r_x>0\) centered
at zero. Only the real germs at zero must agree. Assume
\(\lvert F_x\rvert\le B_x\) throughout each closed disk and polynomial
bounds on both \(B_x\) and \(1/r_x\) in \(1+\|p(x)\|\).

`RayDisks.analyticAt` gives real analyticity at zero. For each fixed
order \(n\), `derivative_bound` gives a polynomial bound on
\(f_x^{(n)}(0)\). Restriction to the real line preserves each derivative
at the origin. The induction uses the agreement of the derivatives on a
neighborhood for the first step, followed by the same argument on the
analytic derivative. Cauchy's estimate gives
\[
  |f_x^{(n)}(0)|\le n!\,B_x\,r_x^{-n}.
\]
The conclusion follows by closure of polynomial bounds under products,
natural powers and domination in norm.

This is an internal analytic estimate for the normalized chamber
entries used in J. Arthur, *A stable trace formula I. General expansions*,
§3, pp. 47–49, (3.14)–(3.15). It allows the disk to shrink with the
spectral parameter. Existence of such disks for a particular family of
intertwining operators requires separate estimates.
