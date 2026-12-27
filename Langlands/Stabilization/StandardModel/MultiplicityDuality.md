# Simple factors paired by a bilinear form

The involutions in Arthur, *The Endoscopic Classification of
Representations*, §4.6, p. 215, Lemma 4.6.1, and Mok, *Endoscopic
classification of representations of quasi-split unitary groups*, §5.8,
pp. 141–142, Lemma 5.8.1, pair summands with their contragredients.
`MultiplicityDualityStatement` gives the finite-dimensional steps for
choosing such partners on the centralizer side. It uses restrictions of
a complex bilinear pairing in the coordinates of `MultiplicitySplitting`.

## Two actions

In the space of $I$ by $J$ matrices take actions $L_g X=A_g X B_g^t$
and $R_g Y=C_g Y D_g^t$ and a complex bilinear form $b$. `Moves` says
that for each $g$ some $h$ satisfies $b(L_g X,Y)=b(X,R_h Y)$ for all
$X,Y$. Require this also for the reversed pairing with actions exchanged.
For invariant pairings of group representations one can take $h=g^{-1}$.
The statement only uses the two transport identities, so the index type
need not itself be a group.

`Perfect b S T` means the restriction to $S\times T$ separates in both
variables. All spaces are finite dimensional. In the group case with an
invariant pairing, perfectness therefore identifies one representation
with the dual of the other.

* A nonzero restriction to two simple subspaces is perfect.
* If $S$ and $T$ split as internal sums of simple subspaces for the
  respective actions, $S\ne 0$ and $S,T$ pair perfectly, there are
  simple $U\subseteq S$ and $V\subseteq T$ paired perfectly by $b$.
* Suppose $S,T,U,V$ are invariant with these inclusions and both
  pairings perfect. The annihilator of $V$ in $S$ is an invariant
  direct complement of $U$. The annihilator of $U$ in $T$ is an invariant
  direct complement of $V$. The two complements pair perfectly.

## Exchanging two factors

Suppose orthogonality for $b$ is symmetric, which holds for symmetric and
alternating forms. If $U,V$ pair perfectly and $b$ vanishes on $U\times U$,
then $U$ and $V$ are disjoint, $V$ pairs perfectly with $U$ in reverse
order, and $b$ restricts perfectly to $U\oplus V$. This permits removing
their sum in the self-dual case. There is no assumption that $b$ vanishes
on $V\times V$.
