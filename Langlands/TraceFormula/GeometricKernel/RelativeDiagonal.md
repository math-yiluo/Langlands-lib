# Relative geometric diagonal

This module gives the rational coset regrouping in the proof of the
proposition in Labesse–Waldspurger, *La formule des traces tordue*,
section “Action de la conjugaison”. It works after the change of variable
$x\mapsto xz$ and removal of the character factor $\omega(z)$ as in
`GeometricKernel.IntermediateDiagonal`.

Write $P_I$ for the rational parabolic at the orbit index $I$ and
$K_I$ for the centrally averaged parabolic kernel with its class
selection. For the signed relative dual matrix $B$, `relativePiece` is
$B(H(x)-t)_{I,J} K_I(x,x)$. Then `relativeDiagonal` is
\[
 D_J(x)=\sum_I\sum_{d\in P_I\backslash P_J}
 B(H(dx)-t)_{I,J} K_I(dx,dx).
\]
The inner quotient uses the subgroup $P_I\cap P_J$ in $P_J$ for every
pair of indices. If $I\not\subseteq J$ the coefficient is identically
zero. Otherwise $P_I\subseteq P_J$. Rational invariance of $K_I(x,x)$
and `OrbitCones.dual_mul` imply descent of the piece, and right translation
of the inner cosets proves $D_J(ax)=D_J(x)$ for $a\in P_J$.

Under `CutoffBoundsStatement`, `intermediateDiagonal_eq_tsum` identifies
the intermediate diagonal at $J$ with
\[
 \sum_{c\in P_J\backslash G(F)} D_J(cx)
 \Gamma(H(cx)-t,H(cx)-H(cxz))_{J,\mathrm{top}}.
\]
For each $I\subseteq J$, `regroup_cosets` transports the finitely
supported product through `rightCosetTower` to the two stages of cosets.
`OrbitCones.shiftGamma_mul` takes the outer factor outside the inner sum.
The product has finite support by `finite_translatedTerm`, so no separate
summability assumption on the inner function is needed even when the
outer factor vanishes. Finite support of the outer factor itself by
`finite_shiftGamma` justifies interchanging its sum with the sum over $I$.

`regroup_full` applies to continuous compactly supported tests, a based
action transporting the root data as in `BasedAction.Transports`, and
a continuous circle character trivial on rational points and the
canonical split centre. It uses `centralAverageStatement`,
`kernelStructure` and `parabolicDescent` to obtain diagonal invariance.
`regroup_class` also assumes `FixesPair`, `JordanStatement` and
`ClassStabilityStatement` to handle the class restriction under
rational twisted conjugation and unipotent multiplication. The formulas
are pointwise. They do not assert absolute integrability over the
intermediate parabolic quotient.
