# Comparing torsion translates in a component

`overlap` gives the conjugacy step for constructing elliptic transversals.
Let $s,r$ be finite-order elements in the same component of $G$ and let
$T,U$ be maximal tori of their respective connected centralizers in $G^0$.
Some $x\in G^0$ carries $T$ to $U$ and conjugates $s$ into $rU$.

Indeed both families of `ComponentFamily.family` are dominant in the same
connected group. Take a common specialization, cancel the left factor
$r^{-1}$, and combine the two conjugating elements. This gives
$x(st)x^{-1}=ru$ for $t\in T$ and $u\in U$. The connected centralizers of
$st$ and $ru$ lie in $T$ and $U$ respectively. Conversely the whole torus
centralizes each corresponding translate, and connectedness of its parameter
space puts it inside the connected centralizer. Transporting centralizers
now gives $xTx^{-1}=U$, so removing the factor $xtx^{-1}$ gives the result.

`conjugate` also verifies preservation of ellipticity under conjugation by
$G^0$, using the induced isomorphism of the centers of the connected
centralizers and the finite-center criterion of `ComponentCentralizer`.
