# Removing the inner twist from a marked ambient cocycle

The calculation in `corrected_twist` compares the cover equation in
`EndoscopicTorus.HasInnerAb` with the one in `TorusResolution.HasAmbientAb`.
Use the cover projection $\pi$ and the conjugator $P$ of
`CorrectedLiftGeometry`. Suppress diagonal embeddings and torus inclusions.
At a fixed $\sigma$ let $U$ lift the inner cochain value modulo the centre,
$t$ be the torus factor, $W$ the covering torus value with
$\sigma t=\pi(W)t$, and $X$ the covering factor. Write $Q$ and $Y$ for the
lifted conjugates by $t$ of $P$ and $U$. Thus $XY=U\sigma(X)W$.

The proof specializes `liftedConjugation` to the whole group, as for the
ambient action in `InnerLawsProof`. A geometric cover point projecting into
the torus belongs to the covering torus. A local lift of a torus point
modulo the centre also belongs to that torus, so its action fixes this
geometric point. The element $K=PU\sigma(P)^{-1}$ projects into the torus
because its projection differs from the translated cochain of the marking
by central factors.

Compute the lifted action of $\sigma t$ on $PU=K\sigma(P)$ in two ways.
Composition with the action of $\pi(W)$, and Galois equivariance together
with the fixed point property for $K$, give
$$
W(QY)W^{-1}=K\sigma(Q).
$$
Substitution and group cancellation yield
$$
XQ^{-1}P=U\sigma(XQ^{-1}P)U^{-1}(P^{-1}WP).
$$
The last factor is precisely the image of the marked covering torus value.
This gives the required correction to the covering factor while leaving
the ambient torus cocycle unchanged in the marked coordinates.
