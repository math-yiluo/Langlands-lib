# Detection of rational elliptic classes in the pair expansion

`PairExpansion.EllipticPrenorms` asks that each rational elliptic point
$p$ admit some special prenorm for the specified twisted inner form $D$.
The base is a number field, the ambient group is connected reductive,
the twist is quasi-semisimple at the identity and the action on the
split component satisfies `SplitRegular`. These are the hypotheses of
the pair expansion. There is no requirement on the quasi-splitness of
the stable centralizer of the prenorm.

`PairExpansionDetectionStatement` is an internal consequence of the
rational block formulas used in the Library's treatment of Labesse,
*Stable twisted trace formula, elliptic terms* (2004), V.1–V.3.
It assumes `RationalExpansionStatement`, `HomogeneousMeasureStatement`,
`EllipticIndexStatement`, `OrbitalSignStatement` and
`OrbitalPoissonStatement`. Under these hypotheses it asserts two facts.

* Vanishing of the omitted sum for all data in
  `PairExpansion.OmittedBlocksVanish` is equivalent to
  `PairExpansion.EllipticPrenorms`.
* With the additional hypotheses `SpecialPairsStatement`,
  `SpecialMeasureStatement`, `SpecialComparisonStatement` and
  `SpecialFinitenessStatement`, the full `PairExpansionStatement`,
  including summability over individual pairs, is equivalent to
  `PairExpansion.EllipticPrenorms`.

The reason for the first equivalence is that the trivial character and
nonnegative test functions give nonnegative rational contributions.
A positive test at a point of a rational orbit detects its contribution.
The blockwise Poisson identity then precludes cancellation among omitted
stable classes for these tests. The second equivalence combines this
observation with `PairExpansionCriterionStatement`. The detection
statement makes no assertion that a class without a special prenorm
actually exists.
