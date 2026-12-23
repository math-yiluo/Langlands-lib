# Weighted correction for conjugation

For the truncation datum $D$, a based action $b$ transporting the root
data and a proper twisted index $J$, let $c_J$ denote `Data.relativeFactor`.
It is a positive constant chosen from the
[measure comparison after integration in the fixed directions](FiberInvariance.md).
The same choice works for all parameters, characters, class sets, tests and
translations in the comparison. Let $d_J(t,0,r)$ be the weighted diagonal
at fixed coordinate zero, $k(r)$ the compact coordinate and $w_J(z,k)$
the [integral of the translated cone factor](ConjugationWeight.md).
`Data.weightedCorrection` is the finite sum

$$
 C_s(f,z,t)=\sum_{J\ne\mathrm{top}} c_J
    \int d_J(t,0,r)\,w_J(z,k(r))\,dr.
$$

The dependence on the character, test and class set in $d_J$ is implicit.
The measure $dr$ is `fiberMeasure`, which includes the complementary split
coordinates, a norm-one Levi fundamental domain and the compact subgroup.

## Convergence and normalization

`weightedRelative` assumes that the automorphism fixes the chosen pair,
that the based action transports the data and that the continuous unitary
character is trivial on rational points and the canonical split subgroup.
It gives a single positivity threshold for the simple root values of $t$,
valid for every adelic test, the full set or any coarse class $s$, every
index including the top, and every translation $z$. Beyond the threshold
both the diagonal $d_J(t,0,\cdot)$ and its product
with $w_J$ are absolutely integrable. The relative integrand on the
parabolic quotient is absolutely integrable as well, and its integral equals
$c_J$ times the displayed fiber integral for that index.

The proof obtains the Siegel covering and relative partition for the
Iwasawa compact in $D$. The Jordan and class stability results supply the
necessary invariance under rational twisted conjugacy and the rational
radical. [Band integrability](BandIntegral.md) and
[the integer-width argument](FiberBand.md) give integrability at zero.
The weighted reduction formula now applies for every $z$.

## Conjugation

Assume `D.HasExpansion b ω d`. Write $f^z(g)=f(zg\theta(z)^{-1})$ and
$J_s^t$ for the integrated geometric kernel. For tests supported in one
compact set and translations in another, `integrated_conjugation_weighted`
gives a common chamber threshold, also uniform over $s$, for

$$
 J_s^t(f^z)=\omega(z)\bigl(J_s^t(f)+C_s(f,z,t)\bigr).
$$

Indeed the shifted integral differs from the original by the proper sum.
Unfold each proper term on the norm-one quotient using its absolute
integrability. Substitution of `weightedRelative` identifies the sum with
$C_s$. The change of variables in the shifted integral supplies $\omega(z)$.

`weightedCorrection_continues` identifies the polynomial continuation of
$C_s$ of degree at most $d$ with the difference between the normalized
conjugated and original continuations. It uses agreement in the deep chamber
with the [unfolded proper sum](ProperUnfolding.md). Thus
`evaluation_conjugation_weighted` gives the same identity for evaluation at
every $t$ with the continued correction. This argument continues the sum as
a whole and makes no assertion of polynomiality for its individual terms.
