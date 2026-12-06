# The strict transform as a scheme over the blowup

Module `StacksFrontier.AlgebraicGeometry.Blowup.Separation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism `f : Y ⟶ X` and an ideal sheaf `I` on `X`, `strictTransformToBlowUp f I` is the morphism from the strict transform of `Y` to the blowup `blowUp I` of `X` in `I`. The strict transform is the closed subscheme of the fibre product `Y ×_X blowUp I` cut out by the sections supported on the inverse image of the exceptional ideal; the map composes that closed immersion with the second projection. The separation statements announced in the module docstring (strict transforms of two closed subschemes, and closures of two constructible closed subsets, made disjoint by an admissible blowup), and the auxiliary results it lists, are not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 5 VII 9.5 | `strictTransformToBlowUp` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/Separation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 1 are kept. The 14 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
