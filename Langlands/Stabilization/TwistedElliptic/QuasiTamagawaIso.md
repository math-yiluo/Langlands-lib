# Comparing Tamagawa measures under an isomorphism

The comparison follows from the cohomological normalization in
[ConnectedTamagawa](ConnectedTamagawa.md) and the component factor in
[QuasiTamagawa](QuasiTamagawa.md). The latter uses the convention of
Labesse, *Nombres de Tamagawa des groupes réductifs quasi-connexes*
(2001), §1.2. All isomorphisms are over the base number field.

## Connected normalization

For isomorphic connected reductive groups, `CovolumeIso.connected_map`
assumes equality of the orders of `AmbientClassH1` for any two identity
resolutions on the respective sides. Take the resolutions witnessing
the normalizations of the two measures. The hypothesis identifies the
numerators of the two cohomological orders, and `sha_card` identifies
the denominators. The pushed measure has this common positive covolume
by [CovolumeIso.covolume](CovolumeIso.md). Uniqueness at that covolume
(`connected_existsUnique_isCovolume`) identifies it with the given
target measure.

## Components over a field

For an isomorphism $e:I\simeq J$ of smooth affine groups, functoriality
of the identity component gives a commuting square of inclusions.
`pointRange` identifies the images of the two inclusions on every test
scheme. Thus `imageEquiv` identifies the cosets
$I^\circ(K)\backslash I(K)$ with $J^\circ(K)\backslash J(K)$ over a
coefficient field $K$. Over $\bar K$ this equivalence commutes with the
Galois action by `coeff_galois`. Using surjectivity on geometric points
and injectivity on cosets, `fixedEquiv` transports the fixedness test
in both directions for all representatives.

A fixed geometric component need not have a $K$-point. The two
equivalences compare the numerator and denominator separately in each
local factor

$$
 \frac{\#\,(I^\circ(K)\backslash I(K))}
 {\#\,(I^\circ(\bar K)\backslash I(\bar K))^{\operatorname{Gal}(\bar K/K)}}
 \qquad(K=F_v).
$$

Equality at every place gives equality of the products (`mass_eq`).

## Quotient measures

Suppose $i:I\to G$ and $j:J\to H$ satisfy $j\circ c=e\circ i$ for
isomorphisms $c:I\simeq J$ and $e:G\simeq H$. The induced map on
adelic points carries the image of $i$ onto the image of $j$. It
induces `orbitEquiv` on the quotients by left multiplication by these
images. In `orbitMeasure_map`,
commutativity on adelic points identifies the measure on the target
image with the pushforward of the measure on the source image. Then
`isMulRightInvariant_map` transports right invariance and
`isCompatible_map_equiv` transports the Weil integration formula along
the ambient, subgroup and coset maps.

`quasi_map` applies this comparison to identity component inclusions.
It assumes the connected measure comparison and `HasOrbitMeasures` for
the target inclusion. The quotient measure retains its total mass under
pushforward, which gives the prescribed target mass by `mass_eq`.
Comparing two connected target measures with the same connected source
measure gives uniqueness on the identity component. Hence
`IsQuasiTamagawa.eq` identifies the transported measure on the whole
group with the given target measure.
