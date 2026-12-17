# Vanishing of nonfixed diagonal blocks of a twisted test operator

`Langlands.TraceFormula.TwistedDiscrete.nonfixedVanishing` proves
[`NonfixedVanishingStatement`](TraceStatement.md#nonfixedvanishingstatement).
Let $\rho$ be a norm-preserving representation of a group $G$ on a complex
Hilbert space $H$. Let $U$ be a unitary operator satisfying
$\rho(\theta g)U=\omega(g)U\rho(g)$ for an automorphism $\theta$ of $G$ and
a unitary character $\omega$. Write $E(V)$ for the closed span of the
irreducible subrepresentations unitarily equivalent to $V$.

Suppose $V$ is irreducible and $U(E(V))\ne E(V)$. Then for every bounded
operator $X$ in the bicommutant of $\rho$,
$$
U(E(V))\perp E(V),\qquad P_{E(V)}XU|_{E(V)}=0,
$$
where $P_{E(V)}$ is orthogonal projection onto $E(V)$. This is an equality
of operators on $E(V)$. The map $XU$ can have a nonzero component from
$E(V)$ to $U(E(V))$, and the proof needs no trace-class hypothesis.

## Proof

**Transport.** For $x$ in an invariant subspace $P$,
$\rho(\theta g)Ux=\omega(g)U\rho(g)x$ belongs to $U(P)$. Since $\theta$ is
surjective, this proves `TwistCovariant.image_invariant`. Conversely, the
preimage under $U$ of a closed invariant subspace of $U(P)$ is a closed
invariant subspace of $P$, since $\omega(g)$ is nonzero. If $P$ is
irreducible, so is $U(P)$ by `TwistCovariant.image_irreducible`.

Given a unitary intertwiner $e:P\to V$, conjugate it by the restrictions of
$U$ to get $e':U(P)\to U(V)$. For $x\in P$,
$$
e'\rho(\theta g)Ux=\omega(g)Ue\rho(g)x
=\omega(g)U\rho(g)ex=\rho(\theta g)e'Ux.
$$
Thus every irreducible copy of $V$ maps to a copy of $U(V)$
(`TwistCovariant.image_mem_equivalentIrreducibles`). The preimage of
$E(U(V))$ under $U$ is closed and contains all these original copies,
so $U(E(V))\subseteq E(U(V))$. Applying the same inclusion to $U^{-1}$,
with automorphism $\theta^{-1}$ and character $g\mapsto\omega(\theta^{-1}g)^{-1}$,
gives the reverse inclusion. This proves `TwistCovariant.image_isotypicPart`.

**Orthogonality.** In `isotypicPart_isOrtho_of_ne`, suppose $E(V)\ne E(W)$
for irreducible $V,W$. Since orthogonal complements are closed, it suffices
to prove orthogonality for each pair of irreducible copies $P\simeq V$ and
$Q\simeq W$. If some $x\in P$ and $y\in Q$ had nonzero inner product,
[`exists_linearIsometryEquiv_of_inner_ne_zero`](../../Representation/Unitary/IrreducibleIntertwining.md)
with both ambient operators equal to the identity would give $P\simeq Q$.
Then $V\simeq W$, so composition with this equivalence and its inverse
would identify the two sets of copies and give $E(V)=E(W)$. This contradiction
proves orthogonality. Taking $U(V)$ and $V$ as the two irreducibles now gives
$U(E(V))\perp E(V)$.

**Compression.** By `topologicalClosure_sSup_invariant`, each isotypic part
$F$ is invariant. Its orthogonal projection commutes with each $\rho(g)$ by
`starProjection_map_comm`. Consequently $X$ commutes with this projection,
so $X$ preserves $F$ (`IsInBicommutant.mapsTo_isotypicPart`). For every
$x\in E(V)$, taking $F=E(U(V))$ gives $XUx\in F\subseteq E(V)^\perp$.
The criterion `Submodule.orthogonalProjectionOnto_eq_zero_iff` makes the
projection of $XUx$ onto $E(V)$ zero. Equality on all vectors gives the
claimed vanishing of `summandCompression`.

## Origin and scope

This Hilbert space argument derives the vanishing from the covariance in
[the definitions](Basic.md). In Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 2, X.5.1, printed p. 1204
(`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`),
writing $\gamma g=(\operatorname{Ad}\gamma)(g)\gamma$ in the formula for
$\rho_{\mathrm{disc}}(x\gamma y,\omega)$ yields the covariance for
$U=\rho_{\mathrm{disc}}(\gamma,\omega)$. The conclusion concerns the
isotypic parts of the representation. The additional contributions from
proper Levi subgroups in the discrete distribution are separate.
