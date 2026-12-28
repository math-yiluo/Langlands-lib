# The centre and derived cover of a stable centralizer

Let $I$ be the stable centralizer `stable hG θ p` over a field of
characteristic zero. Let $R$ be a torus resolution of its inclusion.
`Centralizer.resolutionCover` supplies the `ProductCover` used in
`ResolutionCharacters`. It is obtained by proving that multiplication

$$
Z(I)\times C_I \longrightarrow I
$$

is fpqc, where $C_I$ is the simply connected cover in $R$. The argument
uses the reductivity of $I^\circ$ included in the resolution.

1. `stable_center_neutral` lifts a geometric point through the projection
   defining the stable group. Its neutral factor in the full centralizer
   transports to $I^\circ$ by `exists_stableIdentityIso`. Dividing out that
   factor gives a point whose image in the ambient group is central, so it
   is central in $I$ by `center_comap_le_of_mono`.
2. `decompose_neutral` uses `reductiveCentralTorusSurjectivity` to lift a
   geometric point of $I^\circ$ to a central torus times the derived group.
   It lifts the second factor once more along the central isogeny from $C_I$.
   `isCentral_stable_of_identityComponent` places the first factor in $Z(I)$.
3. `nonempty_productCover` represents the full centre by a closed subgroup.
   The two decompositions show that the homomorphism from its product with
   $C_I$ lifts every geometric point. The underlying scheme is therefore
   covered by `AbelianScheme.surjective_of_algClosed_point_lifting`, a lemma
   for arbitrary morphisms over a base. Flatness follows from
   `GroupScheme.flat_of_surjective` since the source has finite type over the
   field and the target is smooth. Affineness gives quasi-compactness.
   `center_le_toralPart` supplies the required factorization of the first
   projection into the full toral subgroup.

The construction is internal to the comparison of rational characters. It
requires no assertion about surjectivity of the product on rational points.
