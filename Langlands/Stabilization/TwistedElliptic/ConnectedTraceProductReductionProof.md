# Pushing a trace product through a closed inclusion

`connectedTraceProductReduction` proves `ConnectedTraceProductReductionStatement`.
Let \(a:A\hookrightarrow H\) be a closed inclusion of connected reductive
groups over \(F\) and \(\rho\) a closed matrix representation of \(H\).
The composite \(\rho\circ a\) is a closed matrix representation of \(A\).
The intrinsic hypothesis supplies a measure \(da\) on \(A(\mathbb A_F)\)
of the required covolume and a trace product for the composite.
`TraceDensity.IsTraceProduct.map_closed` carries that product to the
adelic image of \(a\). It keeps \(da\) itself in the covolume condition.
In particular, the character module, the connected order and the one
family of parameter volumes chosen for this module remain unchanged.

## Subgroups and charts

Let \(j\) be the adelic map from \(A(\mathbb A_F)\) to \(H(\mathbb A_F)\). It is
a closed embedding by `AdelicGroupPoints.isClosedEmbedding_map`. Projection
to a place commutes with \(j\) and the local map is injective by monicity of
the closed immersion. Thus \(j\) preserves and reflects triviality at every
place. Restriction gives topological group isomorphisms onto the adelic
image, onto its subgroup supported at each single place and onto its
subgroup trivial at each prescribed finite set of places.

The restricted representation on each local factor gives exactly the
matrix entries of \(\rho\) on its image. In `LocalTraceMeasure.map_equiv`
the parameter map of a chart is composed with the group isomorphism.
The strict derivatives stay the same, so the tangent matrices, trace Gram
determinant and density are unchanged. This transports a nonsingular chart
forward. For the universal limit condition one pulls each image chart back
by the inverse. Its ball is precisely the preimage of the original ball,
so its mass for the source measure equals the image mass for every radius.

## Boxes and the outside normalization

Push the subgroup measure and all one-place and outside measures through
the respective isomorphisms. They remain Haar measures. Composing the
subgroup pushforward with the ambient inclusion gives \(j_*da\).
For any box allowed by `BoxMeasures.formula`, every factor belongs to the
image of \(j\). Take inverse images of the outside set and of the one-place
sets. The resulting box is the inverse image of the original one. Indeed,
the product in the definition of `box` uses only the finitely many specified
places, where all factors have preimages. Multiplicativity and injectivity
of \(j\) then identify the products in their given order. All the maps used
to compute masses are measurable embeddings, so the equality applies to
arbitrary sets in the box formula. The original formula now gives the
product of the transported masses.

For `BoxMeasures.UnitLimit`, let \(D\) be its compact identity neighbourhood
in \(A(\mathbb A_F)\). Since \(j\) is an embedding, there is an ambient
identity neighbourhood \(U\) with \(j^{-1}(U)\subseteq D\). Choose a compact
identity neighbourhood \(K\subseteq U\) by local compactness. Then
\[
  E=K\cup j(D),\qquad j^{-1}(E)=D.
\]
Thus \(E\) is an ambient compact identity neighbourhood whose intersection
with every outside subgroup pulls back to the corresponding intersection
with \(D\). The outside masses agree for every finite set, giving the same
limit one. This argument also covers the case where \(j(D)\) has empty
ambient interior.
