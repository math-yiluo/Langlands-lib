# Invertible objects in the derived category of a commutative ring

Module `StacksFrontier.Homology.DerivedCategory.Monoidal.Invertible`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`DerivedCategory.Invertible.isInvertible_iff_locallyShiftedUnit` (Tag 0FNT): for the symmetric monoidal structure chosen by `derivedCategory_symmetricMonoidalCategory`, a derived module is tensor-invertible exactly when it is locally a shift of the unit (`IsLocallyShiftedUnit`): near each prime there is a principal localization on which derived scalar extension is the ring in a single degree. For a perfect object, by `isLocallyShiftedUnit_of_isPerfect_of_maximalFibre_finrank`, a sufficient test for this local form is that at each maximal ideal the derived residue-field fibre has one-dimensional cohomology in a single degree, possibly depending on the ideal, and zero cohomology otherwise.

By the same theorem, an invertible object is perfect and splits as a bounded direct sum of its cohomology modules placed in their degrees (`SplitsAsCohomology`). Each cohomology module is finite projective. More precisely the ring admits a finite product decomposition indexed by the relevant degrees, and each such cohomology module is restricted from an invertible module over its factor (`HasInvertibleCohomologyDecomposition`). This allows different shifts on different pieces of the spectrum. The proof passes from invertibility to perfection and fibre rank, then uses the local forms to obtain the projective decomposition and construct the inverse.

The file also proves `simple_of_endomorphism_eq_zero_or_isIso`: in a category with zero morphisms in which every monomorphism splits, an object with nonzero identity all of whose endomorphisms are zero or isomorphisms is simple. It shows that the shifted field is simple over a field, hence so is an invertible object there.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0FNT](https://stacks.math.columbia.edu/tag/0FNT) | `isInvertible_iff_locallyShiftedUnit` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/DerivedCategory/Monoidal/Invertible.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
