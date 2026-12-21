# The Hilbert space trace of a lifted self-intertwiner

Arthur, *On elliptic tempered characters*, Acta Math. 171 (1993), §2,
pp. 87–88, decomposes the induced representation under the R-group
cover and the ambient group with summands $\rho^\vee\otimes\pi_\rho$.
Equation (2.3) expresses the resulting trace as a sum of characters.
`RGroup.TraceStatement` isolates that operator calculation. It uses
`Langlands.Analysis.OperatorIdeals.operatorTrace` on complex Hilbert
spaces, which can be infinite-dimensional.

## Operators and coordinates

Let $E$ be the finite cover and let $a$ range over `Label Z χ`, the
irreducible classes with the specified scalar action of $Z$. Write
$\rho_a$ for the chosen representative, $p_a=\pi(a)$, $H$ for the
ambient space and $V_p$ for a constituent space. The operator $R(r)$
models the lifted self-intertwiner of (2.2). `Copies a` indexes the
chosen finite basis. In the dual basis the entry in row $j$, column $i$
is the entry in row $i$, column $j$ of $\rho_a(r^{-1})$. This is
`dualEntry a r j i`.

A `Resolution` gives bounded maps $I_{ai}:V_{p_a}\to H$ and
$P_{ai}:H\to V_{p_a}$ such that
\[
 P_{ai}I_{aj}=\delta_{ij}\,1,\qquad \sum_{a,i} I_{ai}P_{ai}=1,
 \qquad R(r)I_{ai}=\sum_j \rho_a^\vee(r)_{ji} I_{aj}.
\]
Only the displayed relations are required. In particular there is no
orthonormality condition on the chosen multiplicity bases. An induced
test operator $A$ and constituent operators $T_p$ are required to satisfy
$AI_{ai}=I_{ai}T_{p_a}$.

## Conclusion and scope

Under these hypotheses $A$ is trace class precisely when each
$T_{p_a}$ is trace class. In this case $R(r)A$ is trace class and
\[
 \operatorname{tr}(R(r)A)=
 \sum_a \operatorname{tr}(\rho_a(r^{-1}))\operatorname{tr}(T_{p_a}).
\]
The right side is the evaluation of `RGroup.virtual π r` by the linear
extension of $p\mapsto\operatorname{tr}(T_p)$. Thus even when different
labels have the same $p$, their coefficients are added. The trace-class
equivalence is a derived operator assertion. Establishing the resolution
for a particular induced representation and verifying trace class for
its Schwartz tests are separate inputs to the local application.
