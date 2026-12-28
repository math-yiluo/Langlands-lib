# Detecting a central torus by determinants

This is a matrix proof of the step that rules out central tori in the
common determinant kernel from `ProjectionDeterminants`.

In a torus chart write the matrix as
$M(z)=\sum_a \chi_a(z)A_a$ by `TorusCentralizer.expansion`. Coefficients
are unique. Indeed, choose a torsion point separating the finite set of
characters and evaluate the difference at its powers. The coefficient
lemma for those powers gives zero at each index.

`projections` first compares coefficients in $M(z)M(w)=M(zw)$, obtaining
$A_a M(w)=\chi_a(w)A_a$. A second comparison, now in $w$, gives
$A_a A_b=\delta_{ab}A_a$. Centrality of the torus in the ambient action
likewise implies that each $A_a$ commutes with that action.

For a nonzero weight $a$, an integral power in a single coordinate
already takes every nonzero complex value. If the torus lies in the
common kernel, the determinants of $1+(\chi_a(z)-1)A_a$ are all one.
The scalar test `vanishing` forces $A_a=0$. Thus the expansion is constant,
and evaluating at the identity shows that the torus is trivial.
