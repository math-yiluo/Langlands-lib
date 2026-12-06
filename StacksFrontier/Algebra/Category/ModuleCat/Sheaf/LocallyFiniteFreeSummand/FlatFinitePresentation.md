# Flat finitely presented modules are locally finite free summands

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LocallyFiniteFreeSummand.FlatFinitePresentation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a ringed space and F a flat sheaf of 𝒪_X-modules of finite presentation in the sense of `SheafOfModules.IsFinitePresentation`. The theorem `Stacks.SheafOfModules.isLocallyFiniteFreeSummand_of_isFlat_of_isFinitePresentation` gives, at each point, an open neighbourhood U on which `F.over U` is a retract of 𝒪_U^⊕n for some n. It applies the covering-sieve theorem `exists_coveringSieve_retract_free` ([08FD](https://stacks.math.columbia.edu/tag/08FD)) to the largest open of X and reindexes each finite free sheaf by `ULift (Fin n)`.

Flatness in the hypothesis is `AlgebraicGeometry.SheafOfModules.IsFlat`; it agrees with `Stacks.SheafOfModules.IsFlat`, the library's other predicate for [03ER](https://stacks.math.columbia.edu/tag/03ER), used by 08FD, by definitional equality of their tensor functors (`isFlat_iff_stacksIsFlat_sheaf`). Everything is in one universe: `RingedSpace.{u, u}` with modules in `u`. The conclusion is local, as in [0FNV](https://stacks.math.columbia.edu/tag/0FNV); the theorem does not assert a global splitting.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08BL](https://stacks.math.columbia.edu/tag/08BL) | `isLocallyFiniteFreeSummand_of_isFlat_of_isFinitePresentation` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/LocallyFiniteFreeSummand/FlatFinitePresentation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
