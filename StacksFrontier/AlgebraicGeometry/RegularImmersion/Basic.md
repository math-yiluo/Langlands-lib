# Relative quasi-regular immersions

Module `StacksFrontier.AlgebraicGeometry.RegularImmersion.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an immersion Z → X and a morphism X → S, `IsRelativeQuasiRegularImmersion` means that the immersion is quasi-regular and the composite Z → S is flat. The definition imposes flatness on the source over the base, not on the ambient X over S, and it does not assert regularity of the immersion by itself.

The module docstring also lists `definingIdealOfHom`, `definingIdeal`, `IsRegularImmersion`, `IsQuasiRegularImmersion` and their membership lemmas; these are declared in `StacksFrontier.AlgebraicGeometry.RegularIdealSheaf.Immersion`, and this file declares only `IsRelativeQuasiRegularImmersion`.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [063S](https://stacks.math.columbia.edu/tag/063S) | `IsRelativeQuasiRegularImmersion` | part (1): relative quasi-regular immersion |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RegularImmersion/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
