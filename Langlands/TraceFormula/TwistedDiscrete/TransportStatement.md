# Transport of the discrete part under a twist

This module states three propositions and does not prove them. Setting: $\rho$ is a
representation of a group $G$ on a complex Hilbert space $H$ with
$\|\rho(g)x\|=\|x\|$; $\theta$ is an automorphism of $G$; $\omega:G\to S^1$ is a
unitary character; and $U$ is a linear isometric equivalence of $H$ with
`TwistCovariant ρ θ ω U`, that is $\rho(\theta g)\,U=\omega(g)\,U\,\rho(g)$. By
[the definitions](Basic.md), this is the relation that Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, X.5.1, printed p. 1204,
give for $U=\rho_{\mathrm{disc}}(\gamma,\omega)$ and $\theta=\operatorname{Ad}\gamma$
(`moeglin-waldspurger-2016-twisted-stabilization-2`). The isotypic decomposition
and the transport below are standard facts on unitary representations, derived
here for this twisted relation. Mœglin–Waldspurger use them without stating them.

In what follows, $U(V)$ is `twistImage U V`, $E(V)$ is `isotypicPart ρ hρ V`, and
"irreducible" means `IsIrreducibleSubrepresentation ρ`: closed, nonzero, invariant
and without proper nonzero closed invariant subspaces.

## TransportStatement

Assume `TwistCovariant ρ θ ω U`.

1. If $V$ is irreducible, so is $U(V)$.
2. $U(\operatorname{discretePart}\rho)=\operatorname{discretePart}\rho$.
3. $U(E(V))=E(U(V))$ for every subspace $V$.
4. $E\in$ `isotypicParts ρ hρ` if and only if $U(E)\in$ `isotypicParts ρ hρ`.
5. For irreducible $V$, $U(E(V))=E(V)$ if and only if $V$ has a twisted
   self-intertwiner: a linear isometric equivalence $A$ of $V$ with
   `IsTwistedSelfIntertwiner ρ θ ω V A`.

The twist $U^{-1}$ is covariant for $\theta^{-1}$ and the character
$y\mapsto\omega(\theta^{-1}y)^{-1}$, so the statements also hold for $U^{-1}$.
The scalars $\omega$ cancel in the intertwining relation
$UTU^{-1}\rho(g)=\rho(g)\,UTU^{-1}$ on $U(Q)$ for an intertwiner $T:Q\to V$, which
gives item 3. For item 5, a unitary intertwiner $S:U(V)\to V$ gives $A=S\circ U|_V$.
Conversely, $A$ gives the unitary intertwiner $U\circ A^{-1}:V\to U(V)$.
Item 5 also needs the orthogonality of inequivalent irreducibles, stated below.

## IsotypicDecompositionStatement

This statement concerns $\rho$ alone.

1. For irreducible $V$: $V\le E(V)\le\operatorname{discretePart}\rho$, and $E(V)$ is
   invariant under every $\rho(g)$. It is closed by definition.
2. For irreducible $V$ and $W$: $E(V)=E(W)$ if and only if
   $W\in$ `equivalentIrreducibles (boundedAction ρ hρ) V`, that is, $W$ is unitarily
   equivalent to $V$. If $E(V)\ne E(W)$, the two are orthogonal
   (`Submodule.IsOrtho`).
3. The closure of the supremum of all isotypic parts is the discrete part:
   `(sSup (isotypicParts ρ hρ)).topologicalClosure = discretePart ρ`.
4. An operator $X$ with `IsInBicommutant ρ X` maps every closed invariant subspace
   $Q$ into itself. The orthogonal projection onto $Q$ commutes with every
   $\rho(g)$ because $\rho(g)^*=\rho(g^{-1})$ also preserves $Q$.

Orthogonality in item 2 is Schur's lemma for irreducible unitary representations.
The compression of the projection onto one irreducible to another is an
intertwiner, hence zero or a multiple of a unitary equivalence.

## MultiplicityTwistStatement

Assume `hU : TwistCovariant ρ θ ω U` and let $P$ be a `PointedIrreducible ρ`, with unit
vector $w_0$ and multiplicity space $M$ = `multiplicity hρ P`.

1. $M\le E(P)$: every value $T(w_0)$ of a bounded intertwiner $T:P\to H$ lies in the
   isotypic part of $P$.
2. Let $A$ be a twisted self-intertwiner of $P$ and $B_A$ =
   `twistedMultiplicityOperator hρ hU P A hA`. Then $\|B_A m\|=\|m\|$ for all $m$,
   and $B_A$ is surjective.
3. If $A'$ is another twisted self-intertwiner, there is $c\in S^1$ with
   $A'x=c\,Ax$ for all $x$ and $B_{A'}m=c^{-1}B_Am$ for all $m$.

Item 3 is the normalization of the multiplicity factor. Writing $X_P$ for the
compression of an operator $X$ to $P$, the product
$\operatorname{tr}(X_PA)\operatorname{tr}(B_A)$ does not depend on the choice of $A$.
$A$ is unique up to a scalar by Schur's lemma: $A^{-1}A'$ commutes with $\rho$
on $P$.
