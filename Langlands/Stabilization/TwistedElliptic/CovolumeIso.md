# Transport of strip covolumes and localization kernels

Let $e:G\simeq H$ be an isomorphism over a number field $F$, and let
$E$ be the induced topological group isomorphism on adelic points.
The two comparisons here follow from the definitions of `IsCovolume`
and `ShaOne` in [ConnectedTamagawa](ConnectedTamagawa.md). They apply
separately to the strip normalization of a possibly disconnected group
and the cohomological normalization of its identity component.

## Character strips

`CovolumeIso.covolume` transports `IsCovolume m t` to
`IsCovolume (m.map E) t` for affine groups. Pullback by $e$ is an
additive equivalence of rational character groups. Injectivity implies
that a character has finite order exactly when its pullback does.
Restricting the equivalence gives `torsion e`, so the torsion orders
$n_G$ and $n_H$ agree.
If $\chi$ is a lifted basis for $H$, then

$$
 e^*\Big(\sum_j b_j\chi_j+\tau\Big)
    = \sum_j b_j e^*\chi_j+e^*\tau .
$$

This identifies the two maps from integral coordinates and a torsion
term to their sum. Bijectivity for $\chi$ therefore implies bijectivity
for $e^*\chi$ (`basis`).

`strip` uses `characterLog_map` to pull back the half-open strip for
$\chi$ to that for $e^*\chi$. The map $E$ also identifies the diagonal
rational subgroups (`principal`). Equivariance for their left actions
lets `domain` pull a fundamental domain back along $E$. Using $e^{-1}$
first provides the existence witnesses for $H$. Now for every lifted
basis $\chi$ and fundamental domain $D$ on $H$, the pushforward satisfies
the following identity, where each mass is converted to a real number by
`ENNReal.toReal` as in `IsCovolume`.

$$
 n_H\,(E_*m)(D\cap\operatorname{logStrip}(\chi))
  = n_G\,m(E^{-1}D\cap\operatorname{logStrip}(e^*\chi)) = t.
$$

Since $E$ is a measurable embedding, the preimage formula applies even
when $D$ is only measurable up to null sets.

## Locally trivial classes

`shaMap` pushes a Galois cocycle and its trivialization over the geometric
adeles along a group morphism. Naturality of the diagonal map and the
coefficient action preserves the equation
$\operatorname{diag}(z_\sigma)=x\sigma(x)^{-1}$. For an isomorphism,
applying its inverse recovers each cocycle value, hence also its class.
The resulting equivalence on `ShaOne` gives `sha_card` without a
finiteness hypothesis.
