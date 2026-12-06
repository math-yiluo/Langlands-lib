# Localizing a dualizing complex away from an element

Module `StacksFrontier.RingTheory.Dualizing.LocalizationAwayDualizing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Over a commutative ring `A`, `uliftDerivedSelfIso` identifies same-universe lifting on `D(A)` with the identity, descending the termwise module equivalence. Consequently `derivedExtensionScalarsIsoLocalizationAway` identifies total derived scalar extension along `A → A_g` with the derived localization-away functor `localizationAwayFunctorAux g`, all in one universe.

If `A` is Noetherian and `K ∈ D(A)` is dualizing, `isDualizingComplex_localizationAway` shows that `localizationAwayFunctorAux g` applied to `K` is dualizing over `A_g`. The proof transports the result that derived extension of scalars along a localization preserves dualizing complexes (Tag 0A7G) across the comparison isomorphism. See [Stacks 0A7G](https://stacks.math.columbia.edu/tag/0A7G) and [0A7H](https://stacks.math.columbia.edu/tag/0A7H).

The module docstring also announces an equivalence with dualizing localizations at a family generating the unit ideal; it is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/LocalizationAwayDualizing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 3 are kept. The 1 left out are not needed by the results for which the extract is made: `Dualizing.isDualizingComplex_iff_localizationAway`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
