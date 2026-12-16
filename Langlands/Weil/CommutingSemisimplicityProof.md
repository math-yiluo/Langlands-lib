# Complete reducibility for commuting images

`Langlands.commutingSemisimplicity` proves
`Langlands.CommutingSemisimplicityStatement.{u, v, w}`. Let a group $G$ act
on a finite-dimensional vector space $V$ over an algebraically closed field
$K$. If the operators $\rho(g)$ commute pairwise, then every subrepresentation
has an invariant complement if and only if each $\rho(g)$ is semisimple.
The field may have any characteristic. The group can be infinite and need
only have commuting image.

## A complement from common eigenlines

The private lemma `invariant_complement` applies to any family $(f_i)$ whose
common eigenspaces span $V$. Given a subspace $P$, choose $Q$ maximal among
subspaces stable under all $f_i$ and disjoint from $P$. Zero is one such
subspace, and finite dimensionality gives the ascending chain condition used
by `set_has_maximal_iff_noetherian`.

Take $x$ in a common eigenspace. If $x$ were outside $P+Q$, then $Kx$ would
meet $P+Q$ trivially. Consequently $Q+Kx$ would still meet $P$ trivially.
Indeed, writing $p=q+ax$ with $p\in P$ and $q\in Q$ puts $ax$ in
$Kx\cap(P+Q)$, so $p=q=0$. Lean uses the modular lattice lemma
`Disjoint.disjoint_sup_right_of_disjoint_sup_left` for this step. Since each
$f_i$ preserves $Kx$, this would strictly enlarge $Q$ while preserving both
conditions. Thus $P+Q$ contains every common eigenspace, and the spanning
hypothesis gives $P+Q=V$. This works even when $P$ is arbitrary.

## From complete reducibility to individual operators

Fix $g\in G$ and let $E$ be the sum of all eigenspaces of $\rho(g)$. Every
$\rho(h)$ preserves each summand by commutativity. The lemma
`eigenspaces_span` uses `Module.End.mapsTo_genEigenspace_of_comm` at exponent
one and then passes to the sum. Complete reducibility supplies an invariant
complement $C$ to $E$. If $C\ne 0$, the restriction of $\rho(g)$ to $C$ has
an eigenvalue by `Module.End.exists_eigenvalue`, since $K$ is algebraically
closed. Its nonzero eigenvector belongs to both $C$ and $E$, a contradiction.
Hence $C=0$ and $E=V$. The argument assumes nontriviality only inside this
contradiction, so it includes $V=0$.

Apply `invariant_complement` to the singleton family indexed by `Unit` with
value $\rho(g)$. Each ordinary eigenspace occurs by using a constant function
on `Unit` for the eigenvalue. Every invariant subspace therefore has a
$\rho(g)$-invariant complement, which gives semisimplicity by
`Module.End.isSemisimple_iff`.

## From individual operators to complete reducibility

Conversely, `Langlands.joint_eigenspaces_span` gives

$$
  \sum_{\chi:G\to K}\ \bigcap_{g\in G}\ker(\rho(g)-\chi(g)\,\mathrm{id}_V)=V
$$

from commutativity and semisimplicity of each operator. For a subrepresentation
$P$, `invariant_complement` now gives a complement stable under every
$\rho(g)$. It defines a subrepresentation. The lemmas `isCompl_toSubmodule`
and `isCompl_of_isCompl_toSubmodule` in `Langlands.FiniteIndexSemisimplicity`
transfer complementarity in the two directions between subrepresentations
and their underlying subspaces.

## Relation to the Weil test

The sole import is [the statement module](CommutingSemisimplicityStatement.md).
Its `Langlands.CommutingSemisimplicityStatement.realWeil` applies the criterion
to the complex subgroup of the real Weil group in characteristic zero.
This connects the elementwise condition of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), §1.5, p. 19,
to the decomposition used in the centralizer calculation in Appendix E.1,
pp. 196–197. The general linear algebra criterion is derived here. The
centralizer calculation itself lies outside this theorem.
