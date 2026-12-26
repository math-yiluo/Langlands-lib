# Integrated elliptic expansion

Write $H=G(\mathbb A)^1$, $\Gamma=G(F)$ and $\Lambda_d$ for the rational
stabilizer of $d$ under twisted conjugation. For a compact support bound
$\Omega$ and a selection $s$, `OrbitRepresentatives.orbitSum` sums
\[
  \int_{\Lambda_d\backslash H}
   \omega(x) f^{\mathrm{av}}(x^{-1}d\theta(x))\,dx
\]
over the finite list of active rational orbits in $s$. Here the average is
over the canonical split centre and the measure is induced by Haar on $H$
with counting measure on $\Lambda_d$.

`integral_orbitPeriod` proves the unfolding identity for each integrable
summand. A fundamental domain for $\Lambda_d$ is constructed by translating
the one for $\Gamma$ by representatives of $\Lambda_d\backslash\Gamma$.
Unfolding the nonnegative sum of norms first proves the absolute convergence
needed for the complex integral.

For the ordinary truncation datum with a compatible based action, take a
continuous character trivial on the rational points and the split centre.
Suppose $s$ is the whole set or one coarse class and is elliptic in the sense
of `Data.IsEllipticSelection`. `Data.integrated_eq_orbitSum` transfers the
elliptic class sum to a fundamental domain in $H$, applies the pointwise
expansion of `RationalOrbits`, and integrates the finite sum using the
compactness estimates of `EllipticCentralizer`. The equality holds for any
such list and every parameter. `Data.elliptic_expansion` uses elliptic
reduction to provide one list working for every test supported in $\Omega$,
with integrability of each term and the equality for `integralFunctional`.
