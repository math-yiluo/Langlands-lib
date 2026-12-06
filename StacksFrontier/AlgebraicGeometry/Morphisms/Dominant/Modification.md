# Modifications of integral schemes

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Dominant.Modification`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A modification of an integral scheme is a proper birational morphism whose source is integral. The file gives the definition `IsModification` (for an integral target), the projections `IsModification.isBirational`, `IsModification.isProper` and `IsModification.source_isIntegral`, and `isModification_id`, the identity modification. The characterization announced in the module docstring is not in the file; since `IsModification` is an abbreviation, it is the definition itself.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0AAZ](https://stacks.math.columbia.edu/tag/0AAZ) | `IsModification` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Dominant/Modification.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 5 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.isModification_iff`, `AlgebraicGeometry.isModification_of`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
