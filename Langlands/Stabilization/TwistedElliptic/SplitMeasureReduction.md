# The common split Haar normalization from the character lattices of stable centralizers

The theorem `splitMeasureStatement_of_inputs` deduces
`Langlands.Stabilization.TwistedElliptic.SplitMeasureStatement` from
three propositions.

* `SplitCentreStatement`, the description of the positive split centre and
  the positive twisted centre (module
  `Langlands.Stabilization.TwistedElliptic.SplitCentre`).
* `StableSplitComponentStatement`, finitely generated character groups of
  stable centralizers, with torsion kernel and finite-index image under
  restriction to a split component.
* `EllipticCharacterStatement`, two character hypotheses sufficient for the
  independence of measures in Lemma V.1.1 of Labesse, *Stable twisted trace
  formula: elliptic terms* (2004). They concern the index of restriction and
  the compatibility of integral character groups.

The last two are stated in `Langlands.Stabilization.TwistedElliptic.SplitMeasureInputs`.
This module does not prove any of the three. It proves that under these
hypotheses one Haar measure on $A_L$ = `positiveTwistedCentre θ` corresponds
to the split Haar measure of every elliptic stable centralizer, as in
Proposition V.1.2 (2004, p. 523). The reduction applies to every
automorphism. It uses neither the invertibility of $\theta-1$ on $A_G/A_L$
assumed on p. 521 nor the coinvariant isomorphism asserted on p. 523.

## First two clauses

`realCharacterDualMap_injective_of_finiteIndex`: a real functional on $X_F(H)$
is determined by its composite with a restriction $X_F(K)\to X_F(H)$ of
finite-index image. The functional is linear, and $m\,\psi$ lies in the image
for $m$ the index.

`isLogChart_of_isSplitComponent`: let $I$ be an affine group of finite type
such that every split component has character restriction with torsion kernel
and finite-index image. Then `centreLog I` is a logarithmic chart. A split
component exists (`exists_isSplitComponent`), and the positive centre is its
positive image (`positiveCentre_eq_imageSubgroup`). So
`isLogChart_of_imageSubgroup` of `Langlands.Stabilization.TwistedElliptic.SplitMeasureAmbient`
applies. With `StableSplitComponentStatement`, `existsUnique_isSplitHaar`
gives `existsUnique_isSplitHaar_stable`, the second clause. The first clause
is `existsUnique_isSplitHaar_ambient`.

## Transport through the positive twisted centre

`EllipticCentreData θ j` collects the properties of a morphism $j : I\to G$
used here:

* $X_F(I)$ is finitely generated;
* `centreLog I` is a logarithmic chart;
* restriction $X_F(G)\to X_F(I)$ along $j$ has finite-index image;
* some split component $a$ of $I$ has `positiveTwistedCentre θ` as the
  positive image of $j\circ a$.

`ellipticCentreData_stable` derives these properties for the stable
centralizer of an elliptic point from the three propositions. The last item
is the twisted clause of `SplitCentreStatement`, applied to the twisted split
component $\iota_p\circ a$ in the definition of `IsElliptic`.

Given such data, the adelic map of $j$ sends the positive centre of $I$ into
$A_L$ (`map_mem`). The resulting homomorphism `hom` is bijective
(`bijective`). For injectivity, `characterLog_map` shows that the logarithm
in $G$ of the image is the composite of `centreLog I` with restriction, and
both `realCharacterDualMap_injective_of_finiteIndex` and the chart are
injective. Surjectivity holds because both groups are positive images of the
same split component. `centreLog_eq` recovers `centreLog I` from the
logarithm in $G$ through `indexPreimage`. Hence the inverse is continuous
(`continuous_mulEquiv_symm`), and `equiv` is an isomorphism of topological
groups between the positive centre of $I$ and $A_L$.

For two such data $j, j'$ with an isomorphism
$\varphi : X_F(I)\cong X_F(I')$ compatible with restriction from $G$:

* `centreLog_equiv_symm`: the identification of positive centres through
  $A_L$ is dual to $\varphi$.
* `isSplitHaar_map`: it carries a split Haar measure on $I'$ to a split Haar
  measure on $I$. It carries boxes of $\varphi\circ\chi$ to boxes of $\chi$
  (`LogBox.preimage_box_of_log`, `LogBox.IsBasis.map`), and $\varphi$
  preserves the order of the torsion subgroup (`LogBox.torsionEquiv`).
* `compatibleSplitHaar`: by uniqueness on $I$, the transport of the split Haar
  measure of $I$ to $A_L$ satisfies `CompatibleSplitHaar` with the split Haar
  measure of $I'$.

`isTwistedHaar_map` concludes that, under `EllipticCharacterStatement`, the
transport of a split Haar measure from one elliptic stable centralizer is a
common normalization (`IsTwistedHaar`).

## The last two clauses

In `splitMeasureStatement_of_inputs` with an elliptic point $p$, the measure
of `isTwistedHaar_map` for $I_p$ exists. Without elliptic points,
`IsTwistedHaar` only asks for a Haar measure. $A_L$ is closed in
$G(\mathbb A_F)$ (`closed_twistedCentre`), hence locally compact, and
Mathlib's `Measure.haar` is one. For uniqueness when an elliptic point $p$
exists, two common normalizations have the same pushforward to
$G(\mathbb A_F)$, namely that of the split Haar measure of $I_p$. The
inclusion of the closed subgroup $A_L$ is a measurable embedding, so pushforward
along it is injective.
