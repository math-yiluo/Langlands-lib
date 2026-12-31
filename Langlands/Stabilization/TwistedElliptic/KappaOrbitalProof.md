# Properness and convergence of the κ-orbital integrals

`kappaOrbital` proves `KappaOrbitalStatement` for a quasi-semisimple origin,
split regular $\theta$, a rational elliptic point $p$, and a coset measure
$dx$ satisfying `IsCosetTamagawa`. Write $X$ for the full adelic coset space
of the stable centralizer and $e:X\to G(\mathbb A_F)$ for its endpoint.
The two tests in the statement are the original $f$ and its average $f^0$
over the positive fixed centre $Z$.

## The two proper maps

`adelicCoset` supplies the endpoint equation even for cosets without a
global adelic representative. `adelicEndpointProper` applies because the
elliptic point is quasi-semisimple. Its proof uses a finite morphism from
the enlarged homogeneous quotient and the comparison of the quotient's
adelic topology with the topology specified by $dx$.

`Kappa.proper_of_endpoint` gives properness of $e$ and of
$\Phi(z,c)=z e(c)$ on $Z\times X$. For the second map, the difference
between the character logarithms of $e(c)$ and $p$ lies in the image of
the split difference operator. Split regularity gives a projection that
kills this image and preserves the fixed directions. Applying it to the
logarithm of $z e(c)$ after subtracting the logarithm of $p$ recovers the
logarithm of $z$. The continuous section of the logarithm then recovers
$z$ itself. This reduces joint properness to properness of the endpoint
and the closed embedding of the positive fixed centre.

## The measure and the orbital weight

A witness to `IsCosetTamagawa` includes an enlargement and its measure
charts. The closed stabilizer theorem and `regular_invariant_of_measures`
give regularity of $dx$, including the Hausdorff and second countability
properties used below and finiteness of the measure on compact sets.

`adelicOrbitSign` identifies the sign at any two endpoints in one orbit
chart. `Kappa.sign_of_orbit` gives local constancy since those charts cover
$X$ by open orbits. For each resolution $R$ and character $\kappa$,
`kappaPairing` transports the measure charts to $R$ and proves continuity
of the circle-valued pairing on them. Thus the product of the sign and
the character is continuous on $X$.

## Compact support and the two integrals

Properness of $e$ makes $f\circ e$ continuous with compact support by
`Kappa.comp_of_isProperMap`. For the averaged test, `Kappa.fixedAverage_comp`
uses the compact set

$$K=\Phi^{-1}(\operatorname{tsupp} f)\subset Z\times X.$$

The integrand vanishes outside the first projection of $K$ uniformly in
$c$. This projection has finite measure for every allowed Haar measure
$dz$. The uniform bound on $|f|$ therefore supplies an integrable dominant
on that projection, giving continuity of
$ c\mapsto\int_Z f(z e(c))\,dz $. The average vanishes outside the compact
second projection of $K$. This controls the averaged test on $X$ directly.

In both cases `Kappa.good_of_pullback` multiplies the pullback by the
continuous weight. Multiplication preserves compact support, and each
resulting continuous compactly supported integrand is integrable for
$dx$. These are the two `Good` conclusions of the statement.
