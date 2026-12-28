# The simple multiplicity factors for a presented centralizer

Arthur, *The Endoscopic Classification of Representations*, §1.4, p. 35, (1.4.8),
and Mok, *Endoscopic classification of representations of quasi-split
unitary groups*, arXiv v5, §2.4, pp. 26–27, (2.4.11)–(2.4.13), describe products of classical
groups on the multiplicity spaces. `MultiplicityBlocksStatement` gives the
simple centralizer factors for the individual tensor blocks used in
Arthur §4.6, pp. 215–216, Lemma 4.6.1, (4.6.2), Corollary 4.6.2, and Mok §5.8, pp. 141–142,
Lemma 5.8.1, (5.8.9). It combines `MultiplicityGroupStatement`,
`MultiplicityFormsStatement` and `SimpleBlocksStatement` with their
indicated splitting, duality, coordinate and plane hypotheses.

Assume `Shape.Presents A`, so the simultaneous image of the actions of $G$
is the specified product subject to its weighted determinant equation.
A `Leg d n` selects a slot and an equivalence of its coordinate set with
`Fin n`. In particular one can use the two halves of the symplectic slot
in the single index set used by `BlockAssembly.Size.U`. The involution
$a\mapsto\bar a$ fixes the orthogonal and symplectic legs and exchanges
the two legs of each general linear group, preserving their indexing.
For the reindexed representation $A_a$ the conclusion `Compatible` gives

$$
 A_a(g)^t P_a A_{\bar a}(g)=P_a,\qquad P_a^t=\epsilon_a P_a,
 \qquad \epsilon_a^2=1.
$$

Here $P_a$ is invertible. It is the reindexed $J$ with sign $-1$ in the
symplectic case and the identity with sign $+1$ otherwise. Continuity of
the slot representation implies continuity after reindexing for any
topological group structure on $G$.

Write $b_{P,Q}(X,Y)=\operatorname{tr}(X^t P Y Q^t)$. The action for legs
$a,b$ on the multiplicity rectangle is $X\mapsto A_a(g) X A_b(g)^t$.

* `Rectangles` matches it to the rectangle for $\bar a,\bar b$ by
  $b_{P_a,P_b}$. If both legs are fixed, there is also an internal
  splitting with sign $\epsilon_a\epsilon_b$.
* `Squares` matches the subspace $X^t=\eta X$, $\eta^2=1$, for $a,a$
  to that for $\bar a,\bar a$ by $b_{P_a,P_a}$. At a fixed leg the
  internal splitting has sign $+1$ for either value of $\eta$.
* `Exchanged` treats the rectangle for $a,\bar a$ internally with sign
  $+1$, using $(X,Y)\mapsto b_{P_a,P_a^t}(X,Y^t)$.

A `MatchedSplit` gives two finite decompositions with the same indices.
An `InternalSplit` gives one decomposition with an involution on its indices.
Both use `SimpleBlocks.Split`, with simple coordinate models and a tensor
decomposition preserving the plane slot. Partners satisfy `DualBlock`.
At a fixed index `FixedBlock` gives the stated sign on the multiplicity
factor and the corresponding product sign with any self-paired parameter
factor and plane power. `Planes` gives simplicity and odd dimension for
equal input degrees. These assertions are local to a choice of legs. They
leave the choice of which blocks occur and how their parameter factors
pair to the description of the adjoint representation.
