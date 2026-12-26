# Elliptic orbital expansion in the norm-one group

Put $H=G(\mathbb A)^1$ and $\Gamma=G(F)$. For a rational element $d$
write $C_d$ for the full twisted centralizer in $H$ and $\Lambda_d$ for
$\Gamma\cap C_d$. The notation `OrbitalMeasures` uses
`TwistedGeometricMeasures` for the restricted twist and the norm-one
image of $d$. Haar measure on $H$ and counting measure on $\Lambda_d$
are fixed. The measures on $C_d\backslash H$ and $\Lambda_d\backslash C_d$
use the same measure on $C_d$ in the two Weil formulas.

When $\omega|_{C_d}=1$, `ellipticOrbitalTerm` is
\[
  \operatorname{vol}(\Lambda_d\backslash C_d)
  \int_{C_d\backslash H}\omega(x)f^{\mathrm{av}}(x^{-1}d\theta(x))\,dx,
\]
where the average uses the canonical split centre. Otherwise the term is
zero. For the trivial character `ellipticOrbitalTerm_one` identifies this
with `TwistedGeometricMeasures.term` of the averaged test restricted to
$H$. This convention uses the entire stabilizer in $H$ and has no
additional discriminant factor.

`rationalOrbitIntegral_eq_orbital` applies `integral_characterDescent`
to the rational stabilizer quotient. Twisted conjugation is constant on
the left $C_d$-cosets, so the multiplier comes entirely from the character.
Properness gives finite covolume by `EllipticFibre`. The descent proves
integrability and identifies the product above with the rational orbit
integral, including the zero case.

`Data.elliptic_orbital_expansion` applies this calculation to
`Data.elliptic_expansion` for an elliptic coarse selection and a compatible
based action. The character is continuous and trivial on both rational
points and the canonical split centre. One finite list of representatives
works for all tests with support in the specified compact set. Compatible
measures exist at each representative. For any such choices the theorem
proves finite covolumes, integrability of all the descended functions and
equality of the sum with `integralFunctional` at every truncation parameter.
