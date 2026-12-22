# Proper relative integrals and conjugation

For a truncation datum `D` and a based action `b`, `relativeIntegral` is
the integral of `Adelic.relativeIntegrand` on
$P_J(F)\backslash G(\mathbb A)^1$ with the quotient of the norm-one Haar
measure by counting measure. Write it as $R_J(t)$. `unfoldedProper` is
the sum of the functions $R_J$ over all intermediate indices except the
full one. These are the parabolic integrals obtained by applying
`GeometricKernel.RelativeIntegral` to the finite sum in
`GeometricKernel.ProperIntegral`.

## Quotient comparison

`properIntegral_eq_unfoldedProper` uses the measure-preserving homeomorphism
from the norm-one rational quotient to the canonical quotient. A norm-one
representative maps to its own class on the canonical quotient. Descent of
the **combined** proper diagonal therefore identifies the pullback of the
canonical integrand with the finite sum of intermediate diagonals evaluated
at norm-one representatives. Given integrability and unfolding of each
intermediate diagonal, linearity of integration yields
$\mathrm{properIntegral}(t)=\sum_{J\ne\mathrm{top}}R_J(t)$.

## Polynomial continuation

Assume `HasExpansion`, `CutoffBoundsStatement`, transport of the based data,
a continuous character trivial on the rational points and the positive
split centre, and a test function. The summation set is the full set or a
geometric class. The two invariance properties of this set are explicit
hypotheses. They hold trivially for the full set. For a class one can use
`ClassStabilityStatement` and `JordanStatement` under the pair hypothesis
as in `Adelic.regroup_class`.

`HasExpansion.unfoldedProper_continues` assumes absolute integrability of
each proper relative integrand for all sufficiently deep $t$. Taking the
maximum of the integrability and descent thresholds allows application of
`Adelic.integral_intermediateDiagonal` and the quotient comparison. The
sum thus has the continuation of the proper correction.

If the individual $R_J$ also have continuations $p_J$ of degree at most
$d$, `HasExpansion.evaluation_conjugation_unfolded` proves for all $t$

$$
 J^t(f^z)=\omega(z)\left(J^t(f)+\sum_{J\ne\mathrm{top}}p_J(t)\right),
 \qquad f^z(g)=f(zg\theta(z)^{-1}).
$$

Indeed, the sum of the $p_J$ continues the same function. Uniqueness
identifies it with `properFunctional` evaluated on $f$, so the claim
follows from `evaluation_eq_add_proper`. This last step uses the individual
continuations as data. The preceding continuation of the sum needs only
individual integrability in addition to the structural hypotheses.
