# Isotypic decomposition of the discrete part: proof

`Langlands.TraceFormula.TwistedDiscrete.isotypicDecomposition` proves
`IsotypicDecompositionStatement` of
[the statement module](TransportStatement.md), in the universes of the statement.
The setting is a representation $\rho$ of a group $G$ on a complex Hilbert space $H$
with $\|\rho(g)x\|=\|x\|$; $\pi$ = `boundedAction ρ hρ` is the same action by bounded
operators. "Irreducible" means `IsIrreducibleSubrepresentation ρ`, $E(V)$ is
`isotypicPart ρ hρ V`, the closure of the sum of the members of
`equivalentIrreducibles π V`, and $W\cong V$ means `UnitarilyEquivalentSubspaces`:
a linear isometric equivalence $W\to V$ intertwining the restrictions of $\pi$.

The decomposition is the standard isotypic decomposition of the discrete spectrum
used by Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
X.5.1, printed pp. 1203–1206 (`moeglin-waldspurger-2016-twisted-stabilization-2`).
The proof below derives it from Schur's lemma for irreducible unitary
representations as the Library states it.

## Auxiliary results

- `isIrreducibleInvariantSubspace_boundedAction_iff`: the irreducible
  subrepresentations of $\rho$ are exactly the irreducible invariant subspaces of
  $\pi$ (`IsIrreducibleInvariantSubspace`). The two definitions list the same four
  conditions in a different order, and $\pi(g)x=\rho(g)x$ (`boundedAction_apply`).
- `mem_equivalentIrreducibles_self`: an irreducible $V$ belongs to
  `equivalentIrreducibles π V`, through the identity of $V$.
- `le_isotypicPart`: for irreducible $V$, $V\le E(V)$.
- `isotypicPart_le_discretePart`: $E(V)\le$ `discretePart ρ` for every $V$, since
  every member of `equivalentIrreducibles π V` is irreducible and the closure is
  monotone.
- `isotypicPart_invariant`: $E(V)$ is invariant, by the Library's
  `topologicalClosure_sSup_invariant` (the closure of a sum of invariant subspaces is
  invariant).
- `isOrtho_topologicalClosure`: if $A\perp B$ then
  $\overline A\perp\overline B$. Orthogonal complements are closed, so $A\le B^\perp$
  gives $\overline A\le B^\perp$; apply this twice, with symmetry of $\perp$.
- `equivalentIrreducibles_eq_of_mem`: if $V$ is irreducible and $W\cong V$, then
  `equivalentIrreducibles π V = equivalentIrreducibles π W`, by symmetry and
  transitivity of $\cong$ (`UnitarilyEquivalentSubspaces.symm`, `.trans`).

## Schur orthogonality

`mem_equivalentIrreducibles_of_not_isOrtho`: if $V$ and $W$ are irreducible and not
orthogonal, then $V\cong W$. Let $p:H\to W$ be the orthogonal projection
(`Submodule.orthogonalProjectionOnto`). If $p$ vanished on $V$, then $W\perp V$
(Mathlib's `orthogonalProjectionOnto_comp_subtypeL_eq_zero_iff`), so there is $v\in V$
with $p(v)\ne0$. The projection commutes with the action: $p(\rho(g)x)=\rho(g)p(x)$
(the Library's `starProjection_map_comm`), so $p$ intertwines $\pi$ with the action
on $W$ (`restrictAction`). The Library's `exists_linearIsometry_intertwining`
(Schur's lemma: $B^*B$ is a scalar for the restriction $B$ of $p$ to $V$) then gives a
linear isometry $U:V\to W$ intertwining the actions. Its range is a closed
(`isClosed_range_linearIsometry`), invariant (`range_linearIsometry_invariant`) and
nonzero (`range_linearIsometry_ne_bot`) subspace of $W$. The action on $W$ has no
closed invariant subspaces other than $0$ and $W$ (`restrictAction_irreducible`), so
$U$ is onto, and `LinearIsometryEquiv.ofSurjective U` is the required equivalence.

## The four parts of the statement

1. For irreducible $V$: `le_isotypicPart`, `isotypicPart_le_discretePart` and
   `isotypicPart_invariant`.
2. `isOrtho_isotypicPart`: if $W$ is irreducible and $W\not\cong V$, then
   $E(V)\perp E(W)$. By `isOrtho_topologicalClosure` and Mathlib's
   `isOrtho_sSup_left` and `isOrtho_sSup_right`, it suffices that $Q\perp Q'$ for
   $Q\cong V$ and $Q'\cong W$. Otherwise Schur orthogonality gives $Q\cong Q'$, and
   then $W\cong Q'\cong Q\cong V$.

   `isotypicPart_eq_iff`: for irreducible $V$ and $W$, $E(V)=E(W)$ if and only if
   $W\cong V$. If $W\cong V$, the two sets of equivalent irreducibles coincide
   (`equivalentIrreducibles_eq_of_mem`), hence so do their closed sums. Conversely, if
   $E(V)=E(W)$ and $W\not\cong V$, then $E(V)\perp E(W)=E(V)$, so $E(V)=0$
   (`Submodule.isOrtho_self`), contradicting $0\ne V\le E(V)$.

   If $E(V)\ne E(W)$, then $W\not\cong V$ by `isotypicPart_eq_iff`, and
   `isOrtho_isotypicPart` gives orthogonality.
3. `topologicalClosure_sSup_isotypicParts`: the closure of the sum of
   `isotypicParts ρ hρ` is `discretePart ρ`. Each isotypic part lies in the closed
   subspace `discretePart ρ`, which gives $\le$. Each irreducible $V$ lies in
   $E(V)\in$ `isotypicParts ρ hρ`, and the Library's `discretePart_le_of_forall_le`
   (a closed subspace containing every irreducible contains the discrete part) gives
   $\ge$.
4. `IsInBicommutant.mapsTo`: let $X$ be in the bicommutant and $Q$ closed and
   invariant. The orthogonal projection $P_Q$ (`Submodule.starProjection`) commutes
   with every $\rho(g)$ (`starProjection_map_comm`), so $XP_Q=P_QX$. For $x\in Q$,
   $P_Qx=x$, so $Xx=P_Q(Xx)\in Q$ (`Submodule.starProjection_eq_self_iff`).

`isotypicDecomposition` assembles these four parts.

## The isotypic part as the closed span of intertwiner values

Let $P$ be a `PointedIrreducible ρ`, with unit vector $w_0$ = `P.point`, and let
`intertwiners π ⊤ P.space (P.invariant hρ)` be the bounded operators
$T:P\to H$ with $T(\pi_P(g)x)=\pi(g)Tx$; `values π ⊤ P.space (P.invariant hρ)` is the
set of their values $Tx$ (both from `Langlands.TraceFormula.L2Factorization`).

- `apply_mem_isotypicPart`: $Tx\in E(P)$ for every such $T$ and $x\in P$. The
  Library's `inner_intertwiners` gives $\langle Ty,Ty\rangle=\langle Tw_0,Tw_0\rangle
  \langle y,y\rangle$, so $\|Ty\|=r\|y\|$ with $r=\|Tw_0\|$. If $r=0$ then $Tx=0$.
  Otherwise $U=r^{-1}T$ is a linear isometry intertwining the actions. Its range is
  closed, invariant, nonzero and has no closed invariant subspaces other than $0$ and
  itself (`range_linearIsometry_irreducible`), so it is an irreducible invariant
  subspace; `linearIsometryRangeEquiv U` makes it equivalent to $P$. Hence the range
  of $U$ is a member of `equivalentIrreducibles π P.space`, and $Tx=r\,Ux$ lies in
  $E(P)$.
- `topologicalClosure_span_values_eq_isotypicPart` (the exported lemma): the closure
  of the span of `values π ⊤ P.space (P.invariant hρ)` is $E(P)$. The inclusion
  $\subseteq$ follows from `apply_mem_isotypicPart`, since $E(P)$ is closed. For
  $\supseteq$, let $Q\cong P$ and let $e:P\to Q$ be an intertwining linear isometric
  equivalence (the symmetric form of $Q\cong P$). Then $T=\iota_Q\circ e$, with
  $\iota_Q$ the inclusion of $Q$ in $H$, is a bounded intertwiner, and every $q\in Q$
  is the value $T(e^{-1}q)$. So the sum of the members of
  `equivalentIrreducibles π P.space` lies in the span of the values, and so does its
  closure in the closure of the span.

  Every bounded intertwiner $T$ is $T_m$ for $m=Tw_0$ in the multiplicity space
  $M$ = `multiplicity hρ P` (`L2Factorization.lift`, `L2Factorization.lift_eval`). So $E(P)$ is the closed span of
  the vectors $T_mx$, which correspond to the tensors $x\otimes m$ when the isotypic
  part is written as $P\otimes M$.
- `multiplicity_le_isotypicPart`: `multiplicity hρ P` $\le E(P)$. Each element of the
  multiplicity space is a value $T w_0$ of a bounded intertwiner
  (`mem_multiplicitySpace`), so this is a case of `apply_mem_isotypicPart`.
