# Gorenstein schemes

Module `StacksFrontier.AlgebraicGeometry.Duality.GorensteinSchemes.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The class `AlgebraicGeometry.IsGorenstein` says that a scheme X is locally Noetherian and that 𝒪_{X,x} is Gorenstein for every x ∈ X, in the sense of `Dualizing.IsGorensteinLocalRing`. The class extends `IsLocallyNoetherian X`, and that parent instance supplies the Noetherian stalk rings for the local condition. No criterion in terms of a dualizing complex is proved here, and the module docstring also lists a characterization of Gorenstein schemes, which is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0AWW](https://stacks.math.columbia.edu/tag/0AWW) | `IsGorenstein` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/GorensteinSchemes/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 4 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.isGorenstein_iff`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
