# Transfer of maximal tori to the quasi-split inner form

This module states one proposition and proves nothing: `QuasiSplitTorusTransferStatement`, Kottwitz's theorem that every maximal torus of an inner form of a quasi-split group transfers to the quasi-split group, over a field of characteristic zero.

The module imports `Langlands.Stabilization.TwistedElliptic.InnerForm`, which defines `overClosure` and `geomIso` and imports `Geom` and `Gal` from `Langlands.Stabilization.TwistedElliptic.StableConjugacy`.

## Notation

$\bar F$ is `AlgebraicClosure F` and $\Gamma$ is `Gal F`, the group of automorphisms of $\bar F$ over $F$. For a group scheme $G$ over $F$, `overClosure G` is its base change $G_{\bar F}$ and `Geom G` is the group $G(\bar F)$, on which $\Gamma$ acts by $g \mapsto \sigma \cdot g$, through its action on the coefficients $\bar F$ (the instance `Langlands.GroupScheme.GaloisPoint.coefficientAction`, module `Langlands.GroupScheme.GaloisPointDescent`). For an isomorphism $\psi : G_{\bar F} \cong H_{\bar F}$, `geomIso ψ` is the induced isomorphism $G(\bar F) \cong H(\bar F)$, also written $\psi$. For a morphism $t : T \to G$, `GroupScheme.affinePointsTarget T.toGrp t (CommAlgCat.of F (AlgebraicClosure F))` is the induced homomorphism $T(\bar F) \to G(\bar F)$, also written $t$.

## The statement

`QuasiSplitTorusTransferStatement` has these hypotheses:

- $F$ is a field of characteristic zero (`[CharZero F]`);
- $G$ is a connected reductive group over $F$ (`IsConnectedReductive G`) and $H$ is a quasi-split group over $F$ (`IsQuasiSplit H`, which includes that $H$ is connected reductive);
- $\psi : G_{\bar F} \cong H_{\bar F}$ is an isomorphism of group schemes over $\bar F$ and $u : \Gamma \to H(\bar F)$ is a function such that $\psi(\sigma g) = u_\sigma \, \sigma(\psi(g)) \, u_\sigma^{-1}$ for every $\sigma \in \Gamma$ and $g \in G(\bar F)$; thus $\psi$ is an inner twist, its Galois discrepancy $\psi \circ \sigma \circ \psi^{-1} \circ \sigma^{-1}$ being conjugation by $u_\sigma$. No continuity or cocycle condition is imposed on $u$;
- $t : T \to G$ is a maximal torus over $F$ (`IsMaximalTorus t`), with $T$ a commutative group scheme over $F$.

The conclusion: there is $x \in H(\bar F)$ such that for every $\sigma \in \Gamma$ some $s \in T(\bar F)$ satisfies
$$x \, u_\sigma \, \sigma(x)^{-1} = x \, \psi(t(s)) \, x^{-1}.$$
That is, every element $x u_\sigma \sigma(x)^{-1}$ lies in the image of $T(\bar F)$ under $e = \mathrm{Int}(x) \circ \psi \circ t$.

The function $u$ is determined by $\psi$ up to multiplication by central elements $z_\sigma$ of $H(\bar F)$, and changing $u_\sigma$ to $u_\sigma z_\sigma$ does not change the truth of the conclusion: $z_\sigma$ is central, so it lies in every maximal torus of $H_{\bar F}$, in particular in $e(T(\bar F))$.

## Equivalence with rationality of the embedding

The conclusion says that $e : T(\bar F) \to H(\bar F)$ commutes with the action of $\Gamma$; for a homomorphism $e : T_{\bar F} \to H_{\bar F}$ between base changes of varieties over the perfect field $F$, this means that $e$ is defined over $F$. Indeed, write $a_\sigma = x u_\sigma \sigma(x)^{-1}$. The hypothesis on $\psi$ and the rationality of $t$ give $e(\sigma s) = a_\sigma \, \sigma(e(s)) \, a_\sigma^{-1}$ for $s \in T(\bar F)$.

- If $a_\sigma \in e(T(\bar F))$, then $\sigma(e(s)) = a_\sigma^{-1} e(\sigma s) a_\sigma \in e(T(\bar F))$, so $a_\sigma$ commutes with it and $e(\sigma s) = \sigma(e(s))$.
- Conversely, if $e(\sigma s) = \sigma(e(s))$ for all $s$, then $a_\sigma$ centralizes $\sigma(e(T(\bar F))) = e(T(\bar F))$. The image $e(T_{\bar F})$ is a maximal torus of $H_{\bar F}$, because a maximal torus of $G$ over $F$ stays maximal over $\bar F$ and $\mathrm{Int}(x) \circ \psi$ is an isomorphism. In the connected reductive group $H_{\bar F}$ a maximal torus is its own centralizer, so $a_\sigma \in e(T(\bar F))$.

## Sources

Kottwitz, *Rational conjugacy classes in reductive groups*, Duke Math. J. 49 (1982), Corollary 2.2 (printed p. 788, PDF p. 4), over a perfect field $F$ (his §0, printed p. 786, PDF p. 2, assumes $F$ perfect in §§1–4): let $G$ be connected reductive and quasi-split over $F$, and let $i : T \to G$ be an embedding over $\bar F$ of an $F$-torus $T$ such that $i(T)$ is a maximal torus and $\sigma(i)$ is conjugate to $i$ under $G(\bar F)$ for every $\sigma$; then some $G(\bar F)$-conjugate of $i$ is defined over $F$. The statement here is the case $i = \psi \circ t$ with the quasi-split group named $H$: for this $i$, the hypothesis on $\psi$ gives $\sigma(i) = \sigma \circ i \circ \sigma^{-1} = \mathrm{Int}(u_\sigma)^{-1} \circ i$, and a field of characteristic zero is perfect. The conjugate $\mathrm{Int}(x) \circ i$ given by the corollary is the map $e$ above, so the conclusion here is that of the corollary by the equivalence just explained.

Kottwitz deduces the corollary from his Lemma 2.1 (printed p. 787, PDF p. 3), whose proof reduces to a simply connected semisimple quasi-split group and applies Steinberg's theorem on rational points of semisimple conjugacy classes defined over $F$ (Steinberg, *Regular elements of semi-simple algebraic groups*, Publ. Math. IHÉS 25 (1965), Theorem 1.7, printed p. 51, PDF p. 4 of the Numdam scan, restated and proved as Theorem 9.8, printed p. 73, PDF p. 26, which is the number Kottwitz cites) to a regular element of a twisted maximal torus. The module `Langlands.Stabilization.Elliptic.SimplyConnectedClassRational` states that theorem of Steinberg in characteristic zero, for strongly regular points over $\bar F$, as `SimplyConnectedClassRationalStatement`.

Labesse, *Stable twisted trace formula: elliptic terms*, J. Inst. Math. Jussieu 3 (2004), Lemma III.3.1 (printed p. 500, PDF p. 29), is a twisted version: for a quasi-split $G^*$ with an automorphism $\theta^*$ fixing an $F$-splitting, a maximal $F$-torus $T$ of $G^*$ and an isomorphism $\psi : S \to T$ over $\bar F$ from an $F$-torus $S$ such that each $\psi \sigma(\psi)^{-1}$ lies in the Weyl group and preserves $T^{\theta^*}$, there is $x$ in the identity component of $(G^*)^{\theta^*}$ with $\mathrm{Ad}(x) \circ \psi$ defined over $F$. Labesse writes that it is essentially Kottwitz's Corollary 2.2, and his proof follows Kottwitz's, through the simply connected cover of the derived group and Steinberg's theorem. His Lemma III.3.1 assumes the torus $T$ in the quasi-split group to be defined over $F$; the statement here, like Kottwitz's corollary, does not. Labesse's proof of Proposition III.3.4 (printed p. 501, PDF p. 30), the existence of prenorms for quasi-semisimple elements, applies Lemma III.3.1.

The module `Langlands.Stabilization.Elliptic.TwistedTorusTransfer` states another form of Kottwitz's corollary, `TwistedTorusTransferStatement`: over number fields, for quasi-split groups whose derived groups are simply connected, for an isomorphism onto a rational maximal torus, with the conclusion read on rational points of the torus. The statement here is over any field of characteristic zero, imposes no condition on the derived group, and concerns an embedding whose image need not be defined over $F$.
