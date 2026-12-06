# Rectifying homotopy-commutative squares

Module `StacksFrontier.Algebra.DifferentialGraded.Module.HomotopyRectification`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For right DG modules over a DG algebra over a commutative ring, `DifferentialGradedModule.HomotopyCommutativeSquare.exists_rectification_of_isAdmissibleEpi` makes a homotopy-commutative square commute strictly by replacing its left arrow by a homotopic arrow when the bottom arrow is an admissible epimorphism. The dual statement `exists_rectification_of_isAdmissibleMono` changes the right arrow when the top arrow is an admissible monomorphism. Using the given graded splitting, lift or extend the degree −1 homotopy, and correct the chosen arrow by its commutator with the differential.

Let f₂ : K₂ → L₂, g₂ : L₂ → M₂ be admissible short exact, with DG maps b : L₁ → L₂ and b′ : L₂ → L₃. If g₂b and b′f₂ are null-homotopic, so is b′b (`DifferentialGradedModule.comp_homotopic_zero_of_isAdmissibleShortExact`). Rectification replaces b, b′ by homotopic maps with both vanishing conditions strict; exactness puts the image of the first in the kernel of the second. Admissibility requires graded splittings, not DG splittings.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09JY](https://stacks.math.columbia.edu/tag/09JY) | `comp_homotopic_zero_of_isAdmissibleShortExact` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/HomotopyRectification.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
