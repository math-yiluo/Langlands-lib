# Homotopies between DG module maps

Module `StacksFrontier.Algebra.DifferentialGraded.Module.Homotopy`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For right DG modules over a DG algebra A over a commutative ring R and DG maps f, g : M → N, `DifferentialGradedModule.Homotopy` (between f and g) is a right A-linear map h of degree −1 satisfying f − g = d_N h + h d_M. `Homotopic` asserts existence of such an h. `Homotopy.exists_comp` gives the homotopy c ∘ h ∘ a between cfa and cga: the equation follows by commuting the outer DG maps past the differentials. `HomotopyCommutativeSquare` includes a chosen h from the top-right composite bf to the bottom-left composite ga, not merely its existence. The module docstring also lists an extensionality lemma for homotopies; it is not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09JN](https://stacks.math.columbia.edu/tag/09JN) | `Homotopy` | homotopy between morphisms |
| [09JN](https://stacks.math.columbia.edu/tag/09JN) | `Homotopic` | homotopic morphisms |
| [09JP](https://stacks.math.columbia.edu/tag/09JP) | `Homotopy.exists_comp` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/Homotopy.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 21 declarations of the source file 20 are kept. The 1 left out are not needed by the results for which the extract is made: `DifferentialGradedModule.Homotopy.ext`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
