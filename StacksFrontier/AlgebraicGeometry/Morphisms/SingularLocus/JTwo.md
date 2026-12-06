# J-2 schemes

Module `StacksFrontier.AlgebraicGeometry.Morphisms.SingularLocus.JTwo`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`AlgebraicGeometry.Scheme.IsJ2` is the property of a locally Noetherian scheme X that the locus of points with regular local ring in Y is open for every locally finite type morphism `Y ⟶ X`. `IsJ2.mk` proves the property from this universal openness assertion; `IsJ2.isOpen_regularLocus` applies it to a particular morphism. Both are direct uses of the definition. The openness condition is on Y and is not restricted to X itself. The module docstring also lists a characterization lemma restating the definition; it is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [07R3](https://stacks.math.columbia.edu/tag/07R3) | `IsJ2` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/SingularLocus/JTwo.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 3 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Scheme.isJ2_iff`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
