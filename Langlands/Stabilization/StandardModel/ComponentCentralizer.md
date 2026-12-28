# Elliptic elements in arbitrary components

These lemmas extend the centralizer arguments in the sigma recursion to
elements of a disconnected group $G$, as needed for the commuting pairs in
Arthur, *Unipotent Automorphic Representations: Global Motivation*, §8.
Write $C$ for the centralizer of $s$ in $G^0$. This is the same subgroup
whether computed using $G$ or $G^0$, and is algebraic for algebraic $G$.

If $Z(C^0)$ is finite, so is $Z(C)$ by `EllipticLift.finite_Z`.
Finiteness of the component group puts some positive power $s^k$ in $G^0$.
This power belongs to $Z(C)$, so a further positive power is the identity.
The separability of $X^d-1$ for positive $d$ gives semisimplicity. Thus
`elliptic` characterizes ellipticity in any component by the center condition
alone.

For reductive $G$ and finite-order $s$, each power of $s$ normalizes $G^0$.
`CentralizerReductive.normalizing` applied to $G^0$ gives reductivity of
$C^0$. In particular `eligible` proves that the recursion applies to $C^0$
for every elliptic $s$.
