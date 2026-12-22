# Canonical factors on a common central extension

`CanonicalProductStatement` converts the normalization of
`Langlands.Endoscopy.Global.TransferData` to the product on pp. 119–120
of Arthur, *A stable trace formula I. General expansions*. It concerns
one datum and any tuple of matching pairs over $V$. The source is the
global $K$-group of a `Setting`, and `TransferSetup` includes the
realized endoscopic datum, auxiliary extension, central characters
and levels. The factors are in normalized orbital coordinates.

## The external inputs

* `ZCover` fixes a global central extension of the source with simply
  connected derived groups. In `OnCover` the endoscopic group for this
  extension is the group $H_1$ of Langlands–Shelstad, *On the definition
  of transfer factors*, §4.4. The auxiliary group can also be a further
  central extension of $H_1$ with the embedding pulled back. This allows
  the auxiliary group to have simply connected derived group even when
  $H_1$ does not. The projections to the original endoscopic group agree.
  `localMap` is the base change of the map to $H_1$ in the chosen local
  coordinates.
* `CanonicalData.lift`, `above` and `unique` give the matching lift
  of §4.4. Its endoscopic point is the projection to $H_1$ and its
  source point projects to the given point on the specified component.
  `descent` uses the LS definition by this lift for relative factors.
  With a further refinement this law requires compatible embeddings.
  `Pieces.relative` uses the three ratios of types I, II and III₂
  and the relative III₁ of LS §§3.2–3.5, 3.7.
* `base`, `law` and `normalized` use Arthur §4, pp. 58–62. The base
  pair has a rational auxiliary point and an adelic source point.
  The local factors compare by the relative law and have the prescribed
  normalization at the base pair, including the hyperspecial choice
  away from ramification. The single-torus adelic pairing occurs with
  exponent $-1$. These data are needed only when comparing matching
  pairs.
* `rational` is the separate global product formula for each of the
  three base point terms on the cover, as on p. 120 by the proof of
  LS Theorem 6.4.A(ii). `compact` is the absolute formula in the
  quasi-split case outside ramification, using the hyperspecial splitting
  for I. The base point values of I for both splittings, II, III₂
  and absolute III₁ are all one off a finite set (`finite`).

## The conclusion

For any finite set $E$ one can take a finite $O$ disjoint from $V$
containing $E\setminus V$ and all exceptional places outside $V$.
For **every** such complete cutoff, the three rational product formulas
become `FactorProduct.Rational`. In particular one may use the same
cutoff for two different base pairs.

If $a_i$ is the correction changing the inherited embedding to the
chosen embedding on the endoscopic Levi (Arthur pp. 117–118), the
canonical product with this correction equals
`(A.product O x).value (A.numerator x a)`. This is (9.5) times (9.6)
in the notation of [FactorProduct](FactorProduct.md). The equality
holds for arbitrary unit scalars $a_i$ by inserting each in the III₂
numerator. Independence of the corrected numerators under changes
of the ambient endoscopic parameter is a separate local restriction law.
