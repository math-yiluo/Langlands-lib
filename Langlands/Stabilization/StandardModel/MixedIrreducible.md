# Invariant subspaces of mixed tensor blocks

`MixedIrreducibleStatement` supplies a linear algebra step in the assertion that a standard representation of symplectic type is irreducible. See Arthur, *The Endoscopic Classification of Representations*, §4.6, pp. 213–214, the fibre product and Rankin–Selberg representations after (4.6.1) and the discussion of self-dual types. See also Mok, *Endoscopic Classification of Representations of Quasi-Split Unitary Groups*, §5.8, pp. 140–141, the matrix action preceding (5.8.4) and the discussion of symplectic type before Lemma 5.8.1.

For a family of pairs of invertible complex matrices $A_g,B_g$ indexed by any type $G$, let $U$ be a subspace of $I\times J$ matrices preserved by
\[
 X\longmapsto A_g X B_g^t.
\]
The index sets $I,J$ are finite. `Independent` requires the pairs with $B_g=1$ to contain either all general linear transformations of the first coordinate or all isometries of some invertible alternating matrix $P$ on that coordinate. No homomorphism law is needed for this calculation.

Under these hypotheses there exists a subspace $W$ of $\mathbb C^J$, stable under every $B_g$, such that $U$ consists exactly of the matrices all of whose rows belong to $W$. In particular if the second action has no nonzero proper invariant subspace, neither does the joint action.

For the ordinary mixed type the symplectic group is the independent first factor, and the full second action can include disconnected elements. In the unitary calculation over the index-two subgroup the general linear case concerns one ordered block. The result isolates the use of independent variation at distinct factors of a fibre product. It assumes that variation and does not by itself prove irreducibility after induction to the full group.
