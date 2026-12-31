# Recovering the matrix ratio from a forward intertwiner

The comparison of families in Arthur, *A stable trace formula I.
General expansions*, §3, pp. 47–48, uses the intertwiner at a shifted
parameter relative to its value at the center. This module derives the
corresponding finite matrix formula from an action on section vectors.
The composition and normalization of intertwining operators motivating
the hypotheses are discussed in Arthur, *Intertwining operators and
residues I. Weighted characters*, Theorem 2.1.

Fix an input \(y=Ju\) in a common source block, with \(J\) a linear
map from a finite Euclidean space into \(H\). For every selected twist
\(x\), assume that the forward map \(R_x(t)\) satisfies, near zero,
\[
  R_x(t)J=K_x A_x(t),\qquad
  R_x(0)z_x(t)=g_x(t) R_x(t)y .
\]
Here \(K_x\) is the target coordinate map and \(A\) is a `UnitaryBlock`.
`IntertwiningBlock` includes these data and injectivity of \(R_x(0)\).
Injectivity of the coordinate maps is unnecessary.

Apply \(R_x(0)\) to \(g_x(t)J A_x(0)^{-1}A_x(t)u\). The first
identity at zero and matrix multiplication cancel the inverse because
the center is unitary. The first identity at \(t\) and the second
identity now identify the result with \(R_x(0)z_x(t)\). Injectivity
gives `ratio`. Pairing with any fixed \(w\in H\) gives `inner`, using
the linear functional \(B\mapsto\langle w,JBu\rangle\). The block can
depend on \(y\) and need not contain \(w\).

`NormalizedRay.ofBlocks` applies this calculation to the normalized
chamber operators transported to the common section space by
`HeightModel.unitary`. Its scalar \(g\) is the fixed-parabolic factor
from `ShiftRatios.fixed` along the chosen ray. The scalar shift data
and forward blocks for each chamber and input section are hypotheses.
Preservation of the inner product under transport gives the required
matrix coefficients on the selected twists.
