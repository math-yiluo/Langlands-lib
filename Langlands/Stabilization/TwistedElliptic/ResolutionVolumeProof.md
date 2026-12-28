# Changing the tori while preserving the enlarged groups and volume

`resolutionVolume` proves `ResolutionVolumeStatement`. Write \(G_*\) for
the group of the quasi-split chart. We keep the two enlarged groups \(H,I\)
and their maps \(j:G_*\to H\), \(i:I\to H\), as well as the central torus
\(z:Z\to H\), from the given enlargement \(P\). The key point is to construct
the tori of a second resolution in those same groups.

## Recovering the central product

For two stable models at the same point, `model_le` gives inclusion of
their images in \(G_*\) by faithfully flat descent from the algebraic
closure, where both images equal the stable centralizer. Applying it in
both directions shows that \(j^{-1}(i(I))\) is also the image of the new
model \(N\).

Consider the multiplication homomorphism
\[
  m:G_*\times Z\longrightarrow H,\qquad (g,t)\longmapsto j(g)z(t).
\]
Centrality of \(z\) gives commutation. Swapping the factors identifies
the underlying map with the fppf surjection in \(P\).
If \(c:C\to G_*\) represents the twisted centre, the overlap condition
gives a factorization \(j c = z a\) with \(a:C\to Z\) a closed embedding.
Compose \(a\) with inversion to get \(e\). On every test scheme, a point
\((g,t)\) in the kernel of \(m\) has \(j(g)=z(t)^{-1}\). Thus \(g=c(x)\)
for some \(x\) and monicity of \(z\) forces \(t=e(x)\). The converse
follows by multiplication. This exhibits \(H\) as the `CentralTorusQuotient`
with kernel the image of \((c,e)\). Its two inclusions agree with \(j,z\).

## The enlarged stable subgroup and the new tori

Let \(K\subseteq G_*\) be the image of \(N\). In `comap_product`,
\(m^{-1}(i(I))=K\times Z\) follows by removing the factor \(z(t)\), which
already belongs to \(i(I)\). The construction in `CentralEnlargement`
uses instead the image of the product of \(N^\circ\) with \(Z\) in \(H\).
The identity component is reductive by the derived cover in the new
resolution. The inverse image of this product image under \(j\) contains
the identity component and the twisted centre, hence all of \(K\) by
`StableModel.range_le_of_isClosedSubgroup`. The lemma
`CentralTorusQuotient.comap_q_eq` now gives the same inverse image
\(K\times Z\) under \(m\). Descent along \(m\) identifies the two subgroup
images in \(H\).

`tori_of_quotient` uses the torus image constructions in `CentralEnlargement`.
For the new resolution it takes the image of the ambient maximal torus
times \(Z\) in \(H\), and the corresponding image for a maximal torus
of \(N^\circ\) inside the ambient torus. The subgroup equality just proved
identifies the latter image with the intersection with \(i(I)\).
The map to the quotient torus of the new resolution descends from the
first factor and is an fppf quotient by this intersection.

## Reusing the measure

`replace` assembles the new enlargement. Because \(q,D,H,I,j,i\) are
unchanged, the adelic space, admissibility predicate, stabilizers and
the transport and orbit conditions in `Enlargement.Inner.Measures` agree
by definition after repackaging the data. The proof takes the original
topology and measure and the original inner group with its descent
isomorphism. The given witness to `Measures` then proves the required
normalization.
