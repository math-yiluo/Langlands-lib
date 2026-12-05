# Finiteness of the division fibres from the place-level statement

The module `Langlands.TraceFormula.PlaceLevelFibreFiniteness` proves that the division fibres of
`Langlands.TraceFormula.DivisionHeckeClassBridge`, `Langlands.TraceFormula.DivisionComparisonFibre`
and `Langlands.TraceFormula.TwoPlaceFibreFiniteness` are finite for every base summand, with no
hypothesis on its dimension, assuming `DivisionOutsideComponentsPlaceLevelStatement`.

## Declarations

- `finite_divisionHeckeFibre_of_placeLevel`: the statement of `finite_divisionHeckeFibre` without
  the dimension hypothesis.
- `finite_divisionComparisonFibre_of_placeLevel`: the statement of
  `finite_divisionComparisonFibre` without the dimension hypothesis.
- `finite_twoPlaceDivisionFibre_of_placeLevel`: the statement of `finite_twoPlaceDivisionFibre`
  without the dimension hypothesis.

## Proof

The proofs are those of the three Library theorems, with the finiteness of the Hecke class of
the base summand taken from `finite_setOf_isInDivisionHeckeClass_of_premises` (module
`Langlands.Automorphic.DivisionAlgebraRelativeHeckeClassFinitenessReduction`), whose premises are
`DivisionOutsideComponentsCommonLevelStatement` (obtained from
`DivisionOutsideComponentsPlaceLevelStatement` by `divisionOutsideComponentsCommonLevel_of_placeLevel`),
`RestrictionSplitCentre.compactQuotientFixedLevelFiniteness` and
`RestrictionSplitCentre.compactQuotientArchimedeanIsotypic`. None of these needs the summand to
be infinite dimensional.

## Source

Deligne–Kazhdan–Vignéras (1984), Section B.1.d–e, printed pp. 79–81; the common compact open
level bound is the Corollary of B.1.e, printed p. 81.
