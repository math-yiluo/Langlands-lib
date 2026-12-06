# Symmetric monoidal structure on complexes of sheaves of modules

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.Monoidal.ComplexesOfModules`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative ring sheaf R on a ringed site, `SymmetricMonoidalComplexes` bundles the symmetric monoidal structure on integer-indexed cochain complexes of R-modules, including the additive and existence data for their tensor. `symmetricMonoidalComplexes` constructs it from the symmetric monoidal sheaf tensor and the signed tensor construction on cochain complexes, in the section universe containing the site universes.

The tensor is the totalized sheaf tensor, and its unit is R in degree zero, as recorded by the two bundled equalities. `cochainComplexMonoidalCategory` extracts the underlying monoidal structure. These statements are about complexes before localization at quasi-isomorphisms.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0FPQ](https://stacks.math.columbia.edu/tag/0FPQ) | `symmetricMonoidalComplexes` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 XVII 4.1.6 | `symmetricMonoidalComplexes` | ⊗ on complexes |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/Monoidal/ComplexesOfModules.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 30 declarations of the source file 29 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.MonoidalComplexesOfModules.cochainComplexSymmetricCategory`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
