# A fixed set of matrix indices for the split section trace

Fix the split diagonal torus of $\mathrm{SL}_2$ over a number field,
`C : TestCompacts` with maximal compact `C.K`, a class in the image of the
torus main term, an ambient norm-one Haar measure and a norm-one test $f$.
Let $A_x$ be the integrated action of $f$ on `discreteSections` at $x\in\mathbb R$.
`sectionBasis` chooses an adapted Hilbert basis at zero. Pulling it back by
`changeTwist` gives `twistedBasis` $b_x$ with a common countable index type
and a single finite set $s$ of indices.

For any bounded linear endomorphism $W$ of the section space at $x$,
`discreteSections_weightedTrace` gives
$$
\operatorname{tr}(W A_x)=\sum_{i\in s}\sum_{j\in s}
\langle b_x(j),A_x b_x(i)\rangle\,\langle b_x(i),W b_x(j)\rangle .
$$
There is no requirement that $W$ preserve the block.

The compact $L^2$ space is second countable and its closed picture is separable.
Apply `AdaptedBasis.exists_basis` to the simultaneous image bound of
`fixedSectionsOp_block`. The identity for the adjoint of isometric conjugation
transports the two bounds back to the original space. Thus the projection
$P_x$ on the selected basis vectors satisfies $P_x A_x=A_x=A_x P_x$.
Since $A_x$ is trace class, the diagonal trace formula applies to $W A_x$.
The right projection kills all terms outside $s$, and expanding the left
projection gives the inner sum.

This is an internal reduction for pairing induced operators with outside
factors in Arthur, *A stable trace formula I*, §3, (3.7)–(3.10) and Lemma 3.2,
pp. 42–45. It is pointwise in the real parameter and does not supply estimates
for the entries of a varying weight.
