# Common compact picture of the diagonal principal series

Fix a number field $F$, the split diagonal torus in $\mathrm{SL}_2$ and
`TestCompacts` $C$ with $C.K$ maximal compact. For a Hecke character
$\chi$, `common_picture` identifies the closed subspaces of $L^2(K)$
defining the upper principal series at any two real twist parameters.
Here $K$ and its measure are those of `testChart` and `compactMeasure`.
The projected compact subgroup of the torus lies in the norm-one
subgroup. By `principalWeight_normOne` the weights agree there, so
`InducingKernel.picture_eq` applies. The resulting linear isometry
`changeTwist` preserves the underlying $L^2$ vector.

For unitary $\chi$, `principalOp_val` identifies the underlying vector of
the integrated operator applied to a vector of this subspace with the
value of `normalizedOp` on it. This follows from `integrated_eq` and
`sectionOperator_apply`, using the chart's Iwasawa measure identity.

Let $\pi$ be a class occurring in the torus `mainTerm` and let $\chi$ be
its `discreteCharacter`. For any norm-one ambient Haar measure $dg$,
`fixedSectionsOp` conjugates the section action at parameter $x$ to the
space at parameter zero. For a norm-one test obtained by restricting an
ordinary test $a$, `fixedSectionsOp_val` gives its action in $L^2(K)$ as
`normalizedOp` at $(a,\chi,x)$ multiplied by `ambientScale` for $dg$.
The calculation combines `discreteSections_action` with `principalOp_val`.
For every norm-one test, `fixedSectionsOp_trace` gives trace class and
equality with the original norm-one section trace by invariance under
isometric conjugation.

This derives a fixed Hilbert space for the split induced actions paired
with outside weights in Arthur, *A stable trace formula I. General
expansions*, §3, (3.7)–(3.10), Lemma 3.2 and the discussion on p. 45.
The isometry identifies the vector spaces, and the kernel acting on the
common space still depends on the twist.
