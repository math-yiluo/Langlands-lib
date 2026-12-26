# Topology and comparison from adelic inputs

`endoscopicCharacterReduction` proves
[`EndoscopicCharacterReductionStatement`](EndoscopicCharacterInputs.md).
It gives the full [endoscopic character assertion](EndoscopicCharacters.md)
conditional on closed edge kernels, control of representatives modulo the
ambient image, and functorial comparison maps. The proof works for every
resolution of every stable inclusion in the statement.

## Descending the two conditions on representatives

For a continuous open homomorphism $f:X\to G$, suppose $H\leq G$ has
closed inverse image. If $x\in\overline H$, the open neighbourhood
$x f(X)$ meets $H$, say $xf(t)\in H$. Since $\overline H$ is a subgroup,
$f(t)\in\overline H$. Openness and continuity give

$$
 f^{-1}(\overline H)=\overline{f^{-1}(H)}=f^{-1}(H).
$$

Thus $f(t)\in H$ and $x\in H$. This is `isClosed_subgroup_of_preimage`.
Surjectivity of $f$ is unnecessary.

`TorusResolution.AmbientImageControlled.closed_compact` applies this
lemma to the class edge $d_R$ and the ambient image $H_R$. With the
notation of the input statement, the continuous map

$$
  (y,t)\longmapsto [y\,d_R(t)]\in C_R/H_R
$$

maps $s\times K$ onto the quotient. Indeed every representative is
$y\,d_R(t)$ times an element of $H_R$, and the latter maps to the
identity. The product of the finite set and the compact set is compact,
so the whole quotient is compact.

## Topology and duality in one resolution

`TorusResolution.characterProperties_of` in
[EndoscopicCharacterTopology](EndoscopicCharacterTopology.md) combines
these conclusions with the two closed edge kernels. The
[coinduced group topology](CoinducedGroupTopology.md) makes the edges
open and continuous, transfers local compactness from the torus points,
and gives Hausdorffness precisely for closed kernels. Continuity of
projection and of the ambient map to adelic classes follows by testing
on the edges. The dual isomorphism pulls characters back along the
quotient map. Its inverse descends characters trivial on $H_R$ and is
continuous by the compact-open argument in that module.

## Comparison between resolutions

Fix a comparison system $D$. Continuity on the relative and ambient adelic
edges gives continuity of the corresponding homomorphisms by the
universal property of the coinduced group topology. For the class
comparison the same test works because `classes_classEdge` identifies its
composite with the edge with projection after the adelic comparison.

The ambient square commutes before projection by hypothesis and after
projection by `ComparisonSystem.ambientToClasses`. The lemmas
`adelic_ambientEdge` and `classes_ambientEdge` spell out its action on
classes obtained by mapping an adelic point of the maximal torus to the
quotient torus. To relate this calculation to actual group elements,
`hasAmbientAb_ambientEdge` uses the identity in the simply connected cover
and the trivial cochain. The torus point extended to geometric adeles is
Galois invariant, so the resulting triple represents the edge.
`hasAmbientAb_edge` then transports this abelianization of the same group
element to the other resolution.

In `ComparisonSystem.comparable`, reversing the indices gives inverse
homomorphisms by composition and identity. Both directions are continuous,
so the maps on the two relative groups are topological group isomorphisms.
They commute with projection by hypothesis. A witness for membership in
the ambient image maps to a witness under ambient comparison. In the
reverse direction one applies the opposite comparison to the witness and
uses the inverse law on the class group. This proves the required
equivalence of membership conditions and completes the reduction.
