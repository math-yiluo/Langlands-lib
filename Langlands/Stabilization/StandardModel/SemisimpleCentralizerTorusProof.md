# Self-centralizing tori of semisimple centralizers

`semisimpleCentralizerTorusCentralizer` proves
`SemisimpleCentralizerTorusCentralizerStatement` in
`Langlands.Stabilization.StandardModel`. Write $Z=Z_G(s)$ and let $H$ be the
connected component of $1$ in $Z$ for the classical topology.

## Why $s$ belongs to $H$

`mem_connectedComponentIn_centralizer_of_semisimple` uses the smooth affine
closure group scheme `MatrixClosure.scheme G`. Its complex points map onto
$G$ because $G$ is Zariski closed. It is connected by
`MatrixClosure.connectedSpace_scheme` and the classical connectedness of $G$.
Lift $s$ to a point $x$ by `MatrixClosure.exists_pointMap_eq`. The matrix
of $x$ under the closed embedding `MatrixClosure.rep G` is $s$, so
`Geometric.semisimple_of_closed_matrix` gives semisimplicity in every
matrix representation. Now `GroupScheme.semisimplePointMaximalTorus` places
$x$ in the image of a maximal torus.

Composing the torus inclusion with the closure embedding gives a subgroup
$S$ of matrices of complex points. The composition formula for these points
puts $s$ in $S$ and $S$ in $G$. By `MatrixClosure.isMatrixTorus_pointsSubgroup`,
$S$ is a matrix torus. Its elements commute and it is classically connected
by `MatrixClosure.isConnected_of_isMatrixTorus`. Thus $S$ is a connected
subset of $Z$ containing $1$ and $s$, so $s\in H$.

## Applying self-centralization twice

Since $T\subseteq H\subseteq Z$, the element $s$ commutes with all of $T$.
Applying the hypothesis $C_H(T)=T$ to $s\in H$ gives $s\in T$. Consequently
$C_G(T)\subseteq Z$. The theorem
`Endoscopy.GeometricTransfer.RealPhase.matrix_centralizer_connected` gives
classical connectedness of this full matrix centralizer for any matrix
torus in a connected Zariski-closed $G$. It uses a smooth connected scheme
centralizer and the connectedness of its image on complex points. Since
$1\in C_G(T)$, we obtain $C_G(T)\subseteq H$. Applying the same hypothesis
to each element of $C_G(T)$ proves the claim.

The two structural results correspond to Corollary 17.36 and Theorem 17.38
of J. S. Milne, *Algebraic Groups* (2017), printed p. 363 (PDF p. 379),
source `milne-2017-algebraic-groups`, SHA-256
`899b0f44f3c3ccfbaf5ed1cf9c180be7a8016b1c0e9709ca0c206304e5bd1cd0`.
The argument needs only containment in a torus at the first step and
requires no conjugacy comparison between $S$ and $T$.
