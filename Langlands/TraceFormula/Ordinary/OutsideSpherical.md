# Bounds on the spherical eigenvalues at outside places

The starting point of Arthur's proof of Lemma 3.2 in *A stable trace
formula I. General expansions*, pp. 43–44, is a representation with given
outside factors. This module derives two elementary consequences of
unitarity for the double coset values attached to those factors. It uses
`HasSphericalCharacter` with the level of mass one, as in the selection
of `TraceFormula.TwistedDiscrete.Selection`.

For a transversal of $KgK/K$ of size $d(g)$ the eigenvalue $f(g)$ is
that of a sum of $d(g)$ unitary translates on a nonzero fixed vector $x$.
`SphericalBounds` requires
\[
  |f(g)| \le d(g),\qquad
  d(g^{-1}) f(g) = d(g)\overline{f(g^{-1})}.
\]
The degrees in this formula come from the chosen transversals, which can
be chosen independently. `sphericalBounds_of_eigenvector` gets the bound
by the triangle inequality. Pairing the sum with $x$ gives
$f(g)\langle x,x\rangle=d(g)\langle x,\rho(g)x\rangle$ because both
level factors drop out. The matrix coefficient at the inverse is the
complex conjugate. Cancelling the nonzero squared norm gives the equality.

`Spherical` imposes these formulas at each place outside the excluded set.
`spherical_of_selected` uses `HeckeSpectrum.transversal_ofPlace` to apply
the outside spherical character equation to one local transversal. The
one-place inclusion is injective, so pulling the sum back preserves every
term. `exists_spherical` uses `HeckeSpectrum.local_spherical` and local
Satake surjectivity to obtain a family with these bounds and the specified
one-place eigenvalues, provided the excluded set contains all bad places.
It makes no assertion about continuation of the resulting Euler products.
