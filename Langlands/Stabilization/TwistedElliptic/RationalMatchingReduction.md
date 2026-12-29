# Matching from the two commutators

`rationalMatchingReduction` proves
[`RationalMatchingReductionStatement`](RationalCommutators.md).
Use the translated inner comparison of the rational prenorm to construct
the [geometric maps](RationalGeometricMaps.md). Take a diagonal factorization
representing the trivial class at the translate by the alignment element,
using `RationalPrenormData.diagonal_factors`. Its quotient coordinate has
trivial class by diagonality. Evaluate the maps on tests and apply
[`TestMaps.base`](RationalBaseGalois.md). The commutator hypothesis now
applies to those same maps and that same factorization. Together with
[`TestMaps.matching`](RationalTestAction.md) these witnesses supply every
conjunct of the matching statement for the given enlargements.
