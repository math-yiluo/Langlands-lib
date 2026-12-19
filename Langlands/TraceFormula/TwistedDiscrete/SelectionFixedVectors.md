# Fixed vectors and smooth fixed vectors in the selection

The selection `IsSelectedIrreducible` of `Langlands.TraceFormula.TwistedDiscrete.Selection`
asks for a nonzero $K$-fixed vector that is also smooth for the archimedean group, because
the infinitesimal character is tested on smooth vectors. This module shows that the
smoothness requirement is automatic when $K$ commutes with the archimedean group. The
selection is then the one of the source: irreducible summands with nonzero $K$-invariants,
infinitesimal character $\nu$ and Hecke character $c$.

## Source

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, X.5.1,
printed pp. 1205–1206 (`moeglin-waldspurger-2016-twisted-stabilization-2`). The selected
subrepresentations are those that have vectors invariant under $\tilde K^V$, on which the
enveloping algebra of $G(F_\infty)$ acts by $\nu$, and on whose $\tilde K^V$-invariants the
spherical Hecke algebra acts by $c^V$. The source does not ask for smooth invariant vectors.
The proof below is Gårding's smoothing (L. Gårding, *Note on continuous representations of
Lie groups*, 1947), applied inside the closed subspace of $K$-fixed vectors.

## The selection condition of the source

`IsSelectedByInvariants I ρ hρ ι ν K GV c V` holds when $V$ is an irreducible
subrepresentation of $\rho$ (`IsIrreducibleSubrepresentation`), $V$ contains a nonzero
$K$-fixed vector, the centre of the enveloping algebra acts on the smooth vectors in $V$ by
$\nu$ (`HasInfinitesimalCharacter`), and the double-coset sums act on the $K$-fixed vectors of
$V$ by $c$ (`HasSphericalCharacter`). It is `IsSelectedIrreducible` without the requirement
that the fixed vector be smooth; `IsSelectedIrreducible.isSelectedByInvariants` is the
implication from the latter.

## Statements

$G$ is a group, $L$ a Lie group modelled on a finite-dimensional real space $A$ (Hausdorff,
second countable), $\iota:L\to G$ a homomorphism, $H$ a complex Hilbert space and $\rho$ a
norm-preserving representation of $G$ on $H$ such that every orbit $y\mapsto\rho(\iota y)x$ is
continuous. $K\le G$ is a subgroup whose elements commute with $\iota(L)$.

- `exists_fixed_smoothVector`: if $V\subseteq H$ is a closed $\rho$-invariant subspace and
  $v\in V$ is a nonzero $K$-fixed vector, then $V$ contains a nonzero $K$-fixed vector
  that is smooth for $\rho\circ\iota$.
- `isSelectedIrreducible_iff_fixed` (for the model $𝓘(\mathbb R,A)$):
  `IsSelectedIrreducible` and `IsSelectedByInvariants` are equivalent.
- `mem_selectedParts_iff_fixed`: the selected isotypic parts are the isotypic parts
  `isotypicPart ρ hρ V` of the $V$ satisfying `IsSelectedByInvariants`.

## The canonical $L^2$

$F$ is a number field, $G$ a connected reductive affine group scheme over $F$, smooth of
relative dimension $d$, and $\rho$ the right regular representation `canonicalL2RightAction`
on $L^2$ of the canonical automorphic quotient, with $L=G(F_\infty)$ embedded by
`ofInfinite`.

- `ofInfinite_mul_eq_of_infinite_eq_one`: an adelic point with trivial archimedean
  coordinate commutes with $G(F_\infty)$.
- `mem_canonicalSelectedParts_iff_fixed`: for a level $K$ whose elements have trivial
  archimedean coordinate, the parts in `canonicalSelectedParts` are the isotypic parts of
  the subspaces $V\subseteq L^2$ satisfying `IsSelectedByInvariants` for $\rho$, $\nu$, $K$,
  $G_V$ and $c$. The continuity of orbits is the Library's
  `continuous_canonicalL2RightAction_orbit`.
- `mem_levelSelectedParts_iff_fixed`: the same at level
  $K^V=\prod_{p\notin V}L_p$ with $G_V=G(\mathbb A^V)$ (`levelSelectedParts`): the
  selection of the source.

## Proof of `exists_fixed_smoothVector`

Let $W=\{x\in V:\rho(k)x=x\ \text{for all}\ k\in K\}$. It is closed, as the intersection of
$V$ with the fixed sets of the bounded operators $\rho(k)$. It is invariant under
$\rho(\iota y)$, since $\iota(y)$ commutes with $K$ and $V$ is invariant. Hence the orthogonal
projection $P$ onto $W$ commutes with every $\pi(y)=\rho(\iota y)$ (the Library's
`starProjection_map_comm`). By the Library's `integratedIsometricSmoothDensity`, the smooth
vectors of $\pi$ are dense in $H$ (the measurability it needs follows from continuity of
orbits and second countability of $L$). Choose a smooth $s$ with $\|v-s\|<\|v\|$. Then
$w=Ps$ lies in $W$, and the orbit map of $w$ is $P$ composed with the orbit map of $s$, so $w$
is smooth. Since $Pv=v$, $\|v-w\|=\|P(v-s)\|\le\|v-s\|<\|v\|$, so $w\ne0$.
