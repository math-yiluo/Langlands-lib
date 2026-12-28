# Existence of a chamber

`TorusChamber.finite_roots` proves finiteness of the nonzero adjoint
weights defined by `IsRoot`. For a nonzero weight vector $X$ choose
an entry $X_{ij}\ne0$. Its character is the corresponding entry of
$tXt^{-1}$ divided by $X_{ij}$. All these functions lie in the span of
the finitely many products of a matrix entry and an inverse entry of
the torus. Distinct characters are linearly independent, giving the
desired bound.

Each root defines a nonzero real linear form on the coordinate space,
as seen by evaluation on a coordinate vector. Finitely many proper
hyperplanes cannot cover this space. Choosing a point outside them and
taking roots with positive evaluation supplies the chamber required
by `BasedTorus` for every maximal charted torus.
