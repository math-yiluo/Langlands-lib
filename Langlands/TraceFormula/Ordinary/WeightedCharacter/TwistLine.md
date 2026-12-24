# Unramified twists through a unitary base point

Let \(L\) be the Levi of a cocharacter of a connected reductive group
over a nonarchimedean local field. Write \(e_L\) for the exponential
from complex additive functionals on the valuation image of \(L(F)\)
to its unramified characters. With residue cardinality \(q\), its value
at \(g\) is \(\exp(-\lambda(H_L(g))\log q)\). This uses the sign in
Waldspurger, *La formule de Plancherel pour les groupes p-adiques d’après
Harish-Chandra* (2003), I.1, pp. 239–240, equation (1) and the definition
of \(H_G\) applied to the Levi.

For a unitary unramified character \(x\) and an imaginary functional
\(v\), `complexTwist` and `unitaryTwist` describe the lines
\[
  \tau(z)=x\,e_L(-izv),\qquad \rho(t)=x\,e_L(tv).
\]
The direction space has the topology of pointwise convergence.
`scaleDirection` realizes multiplication by a real scalar in that space.

`TwistLineStatement` takes an irreducible inducing representation with
`LeviNormalization`, including square integrability modulo the split
center. A compact subgroup with the properties of `OppositeCompact`
exists. At any such compact subgroup, continuation data and invariant
positive forms exist. For each choice of these, `OnTwists` gives one
regular fraction for the inverse canonical scalar with denominator
nonvanishing on the unitary locus, and a dense set \(B\) therein.

For **every** \(x\), evaluation at \(t=1\) maps the directions onto the
unitary characters. The directions for which \(\rho(1)\in B\) are dense.
Every direction satisfies \(\rho(0)=x\), \(\tau(it)=\rho(t)\) after
inclusion, and analyticity of each character evaluation of \(\tau\).
Whenever \(\rho\) meets \(B\), the set of such times is dense and the
two continued compact operators there have the scalar normalizations
and real analytic isometric extensions of `HasPolarOperators` on the
whole real axis. This includes the time zero even for \(x\) outside
\(B\). The normalizing factors and extensions may depend on the line.

This specialization of `SquareLineStatement` uses the compact existence
in `AdaptedCompactStatement` and openness of the imaginary parameter
quotient. Its scalar normalization uses Waldspurger IV.3, pp. 285–287,
through `SquareLine`. It gives the linewise regularity used in Arthur,
*Canonical normalization of weighted characters and a transfer conjecture*
(1998), §2, pp. 5–8, for this opposite pair.
