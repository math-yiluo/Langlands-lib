# Dual indices of the simple multiplicity factors

Arthur, *The Endoscopic Classification of Representations*, §4.6, p. 215,
Lemma 4.6.1, and Mok, *Endoscopic classification of representations of
quasi-split unitary groups*, §5.8, pp. 141–142, Lemma 5.8.1, require an
involution on the summands of the adjoint representation. This file
isolates the refinement on the centralizer side. `DualSplittingStatement`
derives two forms of compatible indexing from `MultiplicitySplittingStatement`
and `MultiplicityDualityStatement`.

Consider finite complex matrix spaces with actions $X\mapsto A_g X B_g^t$
and, when two actions are involved, $Y\mapsto C_g Y D_g^t$. Require the
joint image of each pair of matrices to be closed under conjugate transpose
as in `MultiplicitySplitting.Closed`. For the complex bilinear form $b$,
require transport across the pairing in each direction as in
`MultiplicityDuality.Moves`.

* For two invariant subspaces $S,T$ paired perfectly by $b$, `Partners`
  gives internal direct sums of simple subspaces $U_k$ of $S$ and $V_k$
  of $T$ indexed by the **same** finite set. Each $U_k$ pairs perfectly
  with $V_k$. This treats two separate blocks exchanged by duality.
* For a single action and an invariant subspace $S$ on which $b$ is
  nondegenerate, suppose also that $b(X,Y)=0$ implies $b(Y,X)=0$ on
  the ambient space. `WithInvolution` gives one internal direct sum of
  simple subspaces $U_k$ of $S$ and a map $d$ with $d(d(k))=k$ such
  that $U_k$ pairs perfectly with $U_{d(k)}$.

`Decomposes` specifies that the sum map is injective with range the
stated space. The empty family is allowed. In applications to group
representations with invariant $b$, the perfect pairings give the
contragredient identifications. The conclusions concern the designated
partners. They impose no vanishing conditions on pairings at other
indices and make no claim about duality on the parameter or plane factors.
