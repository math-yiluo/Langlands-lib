# Splitting a mixed trace on the test block

Arthur, *A stable trace formula I. General expansions*, §3, (3.7)–(3.10)
and Lemma 3.2, separates the outside factor from the operator in the
weighted spectral term. This module derives a version of the chamber
calculation in which one tests the operator against a fixed finite block.

`Operators.mixedSum` forms the sum of $c_Q(\Lambda)T_Q(\Lambda)$ divided
by the chamber denominators. Its matrix elements are the scalar chamber
sums for the products of $c$ with the corresponding matrix elements of
$T$. Suppose $c$ has simultaneous Levi limits $p(U)$, the test action
$A$ is trace class and unchanged by projection on either side to a finite
basis block, and the matrix elements of $T$ on that block are smooth
families. Then `InducingKernel.trace_mixedSum_limit` gives the limit

$$
\sum_U p(U)\operatorname{tr}(T_{U,\mathrm{block}} A)
$$

as the parameter tends to zero off the walls. The proof expands both
traces on the block and brings the finite Levi sum inside the two basis
sums. `product_induced` supplies each scalar limit. The entries of
`blockInduced` are exactly the induced values in that calculation.

For the split diagonal torus of $SL_2$, `Upper.mixedTrace` takes the filter
limit of the mixed trace with `normalizingFamily` and a norm-one test on
`discreteSections`. `mixedTrace_limit` proves convergence under the
simultaneous scalar limits and `TestFamilies`. `ae_mixedTrace_eq` therefore
expresses the limit almost everywhere as the sum of `outsideAt` times the
corresponding `chamberWeight` traces. It assumes that the discrete character
is unramified off $V$ and that the matrix elements on the test block are
smooth families at almost every twist. The proof uses
`ae_normalizing_hasLimits` for the scalar input. No value of the filter
limit on exceptional twists is used.
