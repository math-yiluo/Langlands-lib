# Transport of the discrete part under a twist: proof

The theorem `Langlands.TraceFormula.TwistedDiscrete.transportStatement` proves
`Langlands.TraceFormula.TwistedDiscrete.TransportStatement` from the module
[`TransportStatement`](TransportStatement.md), with the same independent universes `uG` (the
group) and `uH` (the Hilbert space). It uses only `propext`, `Classical.choice` and `Quot.sound`.

Setting and notation are those of the statement. $\rho$ is a representation of a group $G$ on a
complex Hilbert space $H$ with $\|\rho(g)x\|=\|x\|$. $\theta$ is an automorphism of $G$ and
$\omega:G\to S^1$ a character. $U$ is a linear isometric equivalence of $H$ with
`TwistCovariant ρ θ ω U`, that is $\rho(\theta g)\,U=\omega(g)\,U\,\rho(g)$. $U(V)$ is
`twistImage U V` (the image `Submodule.map` of $V$ under $U$), $E(V)$ is `isotypicPart ρ hρ V`,
and $\pi$ is `boundedAction ρ hρ`, the action by bounded operators that is used in
`equivalentIrreducibles` and `UnitarilyEquivalentSubspaces`. The mathematical setting is
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, X.5.1, printed
pp. 1203–1204 (`moeglin-waldspurger-2016-twisted-stabilization-2`), where
$U=\rho_{\mathrm{disc}}(\gamma,\omega)$. The proof below is the standard argument for unitary
representations; it does not follow a written proof in that source.

## The inverse twist

* `TwistCovariant.apply_eq`: $\rho(g)\,U x=\omega(\theta^{-1}g)\,U\rho(\theta^{-1}g)x$, the
  covariance at $\theta^{-1}g$.
* `TwistCovariant.symm_apply_eq`:
  $U^{-1}\rho(g)y=\omega(\theta^{-1}g)\,\rho(\theta^{-1}g)\,U^{-1}y$. Apply $U$ to both sides and
  use the covariance at $\theta^{-1}g$ with $x=U^{-1}y$.
* `TwistCovariant.symm`: $U^{-1}$ is covariant for $\theta^{-1}$ and the character
  `inverseTwistCharacter θ ω`, $y\mapsto\omega(\theta^{-1}y)^{-1}$. This is
  `TwistCovariant.symm_apply_eq` multiplied by $\omega(\theta^{-1}g)^{-1}$; the factor is nonzero
  because it lies on the unit circle.

Every result below for $U$ therefore also holds for $U^{-1}$. Together with
`twistImage_symm_twistImage` ($U^{-1}(U(P))=P$) and `twistImage_twistImage_symm`
($U(U^{-1}(P))=P$) this gives the reverse inclusions.

## Invariant and irreducible subspaces (item 1)

* `TwistCovariant.invariant_twistImage`: if $P$ is $\rho$-invariant, so is $U(P)$, since
  $\rho(g)Ux=U\big(\omega(\theta^{-1}g)\rho(\theta^{-1}g)x\big)$.
* `TwistCovariant.irreducible_twistImage`: if $V$ is irreducible, so is $U(V)$. The image is closed
  because $U$ is a homeomorphism, and nonzero because $U^{-1}(U(V))=V$. It is invariant by the
  previous item. If $W\le U(V)$ is closed and invariant, then $U^{-1}(W)\le V$ is closed and
  invariant by the previous item for $U^{-1}$, hence $0$ or $V$; applying $U$ gives $W=0$ or
  $W=U(V)$.

## Images of closures of sums (items 2 and 3)

`twistImage_topologicalClosure_sSup`: let $S$ and $T$ be sets of subspaces with $U(Q)\in T$ for
$Q\in S$ and $U^{-1}(Q)\in S$ for $Q\in T$. Then $U$ maps the closure of $\sup S$ onto the closure
of $\sup T$. The image of $\sup S$ is the supremum of the images (the Galois connection
`Submodule.gc_map_comap`), which is at most $\sup T$. Conversely each $Q\in T$ is $U(U^{-1}Q)$ with
$U^{-1}Q\in S$. Closures are then compared with `Homeomorph.image_closure`.

* Item 2, `TwistCovariant.twistImage_discretePart`: take $S=T$ the irreducible subrepresentations,
  and use `TwistCovariant.irreducible_twistImage` for $U$ and for $U^{-1}$.
* Item 3, `TwistCovariant.twistImage_isotypicPart`: take $S$ = `equivalentIrreducibles π V` and
  $T$ = `equivalentIrreducibles π (U V)`. The two conditions are
  `TwistCovariant.twistImage_mem_equivalentIrreducibles` for $U$ and for $U^{-1}$, rewritten with
  $U^{-1}(U(V))=V$. That theorem combines irreducibility of $U(Q)$ with
  `TwistCovariant.unitarilyEquivalent_twistImage`: if $e:P\to Q$ is a unitary equivalence with
  $e\,\pi(g)=\pi(g)\,e$ on the invariant subspace $P$, then $UeU^{-1}:U(P)\to U(Q)$ is one too.
  For $y\in U(P)$ and $x=U^{-1}y$, put $h=\theta^{-1}g$. Then
  $U^{-1}\pi(g)y=\omega(h)\,\pi(h)x$, so
  $UeU^{-1}\pi(g)y=\omega(h)\,U\pi(h)e x=\pi(g)\,U e x$ by `TwistCovariant.symm_apply_eq` and
  `TwistCovariant.apply_eq`. The scalars $\omega(h)$ cancel.

`isIrreducibleSubrepresentation_iff_boundedAction` identifies `IsIrreducibleSubrepresentation ρ`
with `IsIrreducibleInvariantSubspace π`; the two differ only in the order of the conditions and in
writing $\rho(g)$ or $\pi(g)$.

## The permutation of isotypic parts (item 4)

`TwistCovariant.mem_isotypicParts_iff`. If $E=E(V)$ with $V$ irreducible, then $U(E)=E(U(V))$ by
item 3, and $U(V)$ is irreducible. Conversely, if $U(E)=E(V)$ with $V$ irreducible, then
$E=U^{-1}(E(V))=E(U^{-1}(V))$ by item 3 for $U^{-1}$, and $U^{-1}(V)$ is irreducible.

## The fixed isotypic parts (item 5)

Three facts about isotypic parts are proved first.

* `le_isotypicPart_self`: an irreducible $V$ lies in $E(V)$, since $V$ is equivalent to itself
  through the identity.
* `isotypicPart_eq_of_mem_equivalentIrreducibles`: if $V$ is invariant and $Q$ is an irreducible
  equivalent to $V$, then `equivalentIrreducibles π Q = equivalentIrreducibles π V` (by
  `UnitarilyEquivalentSubspaces.trans` and `.symm`), so $E(Q)=E(V)$.
* `unitarilyEquivalent_of_le_isotypicPart`: an irreducible $W$ with $W\le E(V)$ is unitarily
  equivalent to $V$. Choose $y\ne0$ in $W$. If $\langle x,y\rangle=0$ for every $x$ in every
  irreducible $Q$ equivalent to $V$, then $\sup$ `equivalentIrreducibles π V` lies in the closed
  subspace $(\mathbb C y)^\perp$, hence so does its closure $E(V)\ni y$, and $\langle y,y\rangle=0$,
  a contradiction. So some such $Q$ and $x\in Q$ have $\langle x,y\rangle\ne0$. Schur's lemma in the
  form `Langlands.Analysis.exists_linearIsometryEquiv_of_inner_ne_zero`, applied with
  $B=B'=\mathrm{id}$, gives a unitary equivalence $Q\to W$ intertwining $\rho$. Composing its
  inverse with the equivalence $Q\to V$ gives $W\to V$.

The two directions of `TwistCovariant.twistImage_isotypicPart_eq_iff` are then as follows. Let
$V$ be irreducible; $W=U(V)$ is irreducible by item 1.

* If $U(E(V))=E(V)$, then $W\le E(W)=U(E(V))=E(V)$ by `le_isotypicPart_self` and item 3. So there
  is a unitary equivalence $e:W\to V$ intertwining $\pi$, and
  `TwistCovariant.exists_twistedSelfIntertwiner` sets $A=e\circ U|_V$. For $x,y\in V$ with
  $y=\rho(g)x$: $\rho(\theta g)Ax=e\,\rho(\theta g)Ux=e\,\omega(g)Uy=\omega(g)Ay$, which is
  `IsTwistedSelfIntertwiner ρ θ ω V A`.
* If $A$ is a twisted self-intertwiner of $V$, then
  `TwistCovariant.unitarilyEquivalent_of_twistedSelfIntertwiner` shows that
  $A\circ U^{-1}:W\to V$ intertwines $\pi$. For $y\in W$, $x=U^{-1}y$ and $h=\theta^{-1}g$:
  $U^{-1}\pi(g)y=\omega(h)\rho(h)x$, and $\omega(h)A\rho(h)x=\rho(\theta h)Ax=\rho(g)Ax$. Hence
  $W$ belongs to `equivalentIrreducibles π V`, so $E(W)=E(V)$ and $U(E(V))=E(W)=E(V)$ by item 3.

The theorem `transportStatement` assembles items 1–5. The proof does not use
`IsotypicDecompositionStatement` from the statement module: the direction "equal isotypic parts imply
equivalence" that item 5 needs is proved here through `unitarilyEquivalent_of_le_isotypicPart`.
