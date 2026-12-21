# Twisted standard parabolics and cutoffs for split SL₂

The theorem `specialLinearTwo` proves [SpecialLinearTwoStatement](SpecialLinearTwoStatement.md)
over every field $F$. It computes the simple roots of the diagonal torus and applies the
single-root calculation of [SingleRootProof](SingleRootProof.md).

## The torus and its roots

For the inclusion $i$ given by $t\mapsto\operatorname{diag}(t,t^{-1})$,
`SpecialLinear.FinSucc.isMaximalTorus_diagonalTorus` gives maximality among tori.
The torus is split by `isSplitTorus_diagonalTorus`, so
`IsMaximalTorus.isMaximalSplitTorus` gives maximal splitness for this same inclusion.

Write $\nu$ for the cocharacter of weight one and $\alpha$ for `rootChar 1 F 0 1`.
The two diagonal weights in the integer coordinate lattice are $1$ and $-1$.
Thus `specialLinearTwo_pairing` evaluates the one-term sum of
`GeneralLinear.latticePairing_coord` as
$$
\langle\alpha,\nu\rangle=(1-(-1))\cdot 1=2.
$$
By `exists_coord_of_mem_roots`, each relative root has coordinates given by the
difference of weights at two distinct indices. The ordered pairs $(0,1)$ and $(1,0)$
give $\alpha$ and $-\alpha$ by injectivity of the coordinate equivalence.
The pairings $2$ and $-2$ are nonzero in $\mathbb Z$ in every characteristic,
which proves `specialLinearTwo_generic`.

The upper right root occurs by `rootChar_mem_roots`, and its negative has negative
pairing. Thus the positive set is $\{\alpha\}$. A decomposition of $\alpha$ as a sum
of two positive roots would give $\alpha=\alpha+\alpha$, contradicting the nonvanishing
of a root by cancellation. This proves `specialLinearTwo_simpleRoots`.

## The two indices

With `SpecialLinear.isConnectedReductive`, maximal splitness, genericity and this
singleton equality, `singleRootTable_of_simpleRelativeRoots_eq_singleton` supplies
all clauses of [SingleRootTable](SingleRoot.md). In particular the full simple set
indexes the whole group, and every based action fixes the unique simple root.
The empty index omits one orbit and has sign $-1$. Its cutoff is Arthur's minimal
parabolic cutoff, the test of strict positivity of the fundamental weight of
$\alpha$. The full index omits no orbits and has sign $+1$ and constant cutoff $1$.
