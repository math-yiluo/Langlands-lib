# Finiteness of elliptic elements on a torus

`patterns` bounds the possibilities for centralizers of torus points
using the weight projections $A_i$ of `CentralTorus`. They sum to one
and for a point $M$ in the chart one has
$A_iM=MA_i=a_iA_i$, with $a_i$ the corresponding character value.
If $X$ commutes with $M$, then
$(a_j-a_i)A_iXA_j=0$. Thus $X$ commutes with every other chart
matrix for which the same equalities of character values hold.
Indeed, compare the two products between $A_i$ and $A_j$ and sum
over both indices. The relation $a_i=a_j$ on a fixed finite index
set has only finitely many possibilities.

Fix such a relation realized by an elliptic element $t$ in a torus
of a connected algebraic matrix group $G$. Its centralizer $C$ in
$G$ is algebraic. Ellipticity makes the centre of $C^\circ$ finite,
so `EllipticLift.finite_Z` and the full Weyl enumeration make the
centre of $C$ finite as well. Every torus point with the given relation
belongs to this finite centre. Injectivity of the chart and finiteness
of the set of relations prove the assertion `finite`.
