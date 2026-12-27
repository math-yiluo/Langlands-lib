# Matrix coefficients of a level extension

Arthur, *A stable trace formula I*, §1, p. 14 and §3, pp. 48–49, uses
$f\times u^V$ with the normalized outside unit in the spectral expansion.
Here the level test has a lift to the norm-one group $H$ and the local
class $\pi$ is unitary with central character $\zeta_V$. The following
calculation compares integrated actions under explicit hypotheses on the
measures and the restriction of the global representation.

## Local quotient

On the local height subgroup $D=G_V^Z$, the product
$$
 f(y)\langle u,\pi(y)v\rangle
$$
is invariant under the local centre $Z_V$. The test transforms by the
inverse character, the second slot is linear, and $\pi$ acts on the centre
by the character. This defines `matrix` on $Z_V\backslash D$.
`matrix_integral` takes a compactly supported lift of $f$ for the local
central measure, applies the compatible quotient integral formula and
passes to the irreducible subspace by its isometric inclusion. It gives
integrability and the matrix element of `action` as the integral against
`d.dq`, the quotient measure compatible with `d.dg` and `d.dz`.

## Global quotient

Write $Z^1=Z\cap H$. For each class in $Z^1\backslash H$ use its chosen
representative $x$. `levelSet` requires $x_V\in D$ and $x^V\in K^V Z^V$.
The projection of the lift vanishes outside this set by extension by zero
and the support of the outside unit. On this set `placeClass` takes the
class of $x_V$ in $Z_V\backslash D$. Its value when $x_V\notin D$ is the
identity class. `AtLevel` assumes the set is measurable and this map is
measurable and sends the restricted global quotient measure $\nu$ to
`d.dq` with factor one. This specifies the volume normalization separately
from the two quotient integral formulas.

Let $i$ be a linear isometric embedding of the local space into the space
of a representation $\rho$ on $H$, with image fixed by $K^V$.
`Localizes` requires for $x_V=y\in D$ and $x^V=z\in Z^V$ that
$\rho(x)iv=\zeta^V(z)i\pi(y)v$. Factoring out the left compact element
extends this identity to $x^V=kz$. On such an element the projected lift
is $f(y)\zeta^V(z)^{-1}$ since the outside unit is one on $K^V$ and
$\zeta^V$ is trivial on $K^V\cap Z^V$. The two scalar factors cancel,
so the global integrand is `matrix` evaluated at `placeClass`.
`Localizes.integral` applies the measure normalization to this identity.

Finally `Localizes.inner_lift` assumes completeness of the ambient space $E$,
continuous orbits, the prescribed
central action on $Z^1$ and compatibility of the global Haar measure,
central measure and $\nu$. Central projection integrates the lift against
$\zeta$ on $Z^1$ with its given right-invariant measure. Applying the
global quotient integral formula identifies the matrix element of the
integrated lift between $iu,iv$ with that of the local action between
$u,v$. The hypotheses on measures and representations are inputs.
