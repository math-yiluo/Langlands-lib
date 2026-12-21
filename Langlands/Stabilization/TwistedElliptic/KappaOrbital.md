# The κ-orbital integral

Fix a rational elliptic twisted point \(p\) and a resolution \(R\) of
the inclusion of its stable centralizer \(I_p\) into \(G\). In the
notation of Labesse (2004), §V.2, p. 524, `Kappa.orbital` is
\[
 O^\kappa_p(f)=
 \int_{H^0(\mathbb A_F,I_p\backslash G)}
     e(I_x)\,\kappa(x)\,f(p^x)\,dx .
\]
The measure argument `dx` is normalized by `IsCosetTamagawa` in the
statement. The characters used here are the global ones in Theorem
V.2.1. `pairing` applies `R.evaluate`, so the character acts on the
image of the adelic abelianized coset in adelic classes. `sign` takes
the product of local Kottwitz signs at the endpoint.

## Evaluation and translation

`endpoint` and `ab` choose values of `HasEndpoint` and `HasAb`.
`endpoint_eq` and `ab_eq` identify the choices with specified values
under the corresponding uniqueness properties. With `R.Abelianization`
and a match \([\kappa]=\omega\), `pairing_translate` proves
\(\kappa(xg)=\kappa(x)\omega(g)\). The proof uses the ambient
abelianization of \(g\) to compute the class of \(xg\), then uses
multiplicativity of the projection and of the character.

`norm_weight` splits the integer unit into the two possible signs and
uses the unit norm of a circle element. `norm_integrand` consequently
identifies the absolute value of the integrand with that of the test
at its endpoint. `good_of_pullback` uses local constancy of the sign
and continuity of the pairing and of the pulled back test. Multiplication
preserves the compact support of the latter, so finiteness of the
measure on compact sets gives integrability.

## Convergence statement

`KappaOrbitalStatement` asks for properness of the endpoint map and
of \((z,x)\mapsto z p^x\) for \(z\) in the fixed positive split centre,
local constancy of the sign, and continuity of the pairing. These are
geometric and analytic conditions for applying the integral to the
test and to the fixed-centre average \(f^0\) in V.2.1. The statement
also asks for continuity, compact support and integrability of both
integrands. It assumes a quasi-semisimple origin and split regularity.
