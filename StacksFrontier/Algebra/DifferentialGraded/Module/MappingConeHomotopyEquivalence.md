# Homotopy equivalences between mapping cones

Module `StacksFrontier.Algebra.DifferentialGraded.Module.MappingConeHomotopyEquivalence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a square of DG maps of right DG modules over a DG algebra A over a commutative ring, between f₁ : K₁ → L₁ and f₂ : K₂ → L₂, let a and b be its vertical maps and c a map on the cones. If the original square and the inclusion and shifted-projection squares commute up to homotopy, and a and b become invertible in the homotopy category K(A), `DifferentialGradedModule.isIso_mappingConeMap_of_isIso` (Tag 09KE) makes c invertible there too. The proof represents the inverses of a and b by DG maps and extends them to a reverse map of cones. Each composite is 1 + e in K(A), with e having zero composites with the inclusion and projection. Admissible exactness gives e² = 0, so each composite is invertible with inverse 1 − e. The claim is about homotopy equivalences, not invertibility of the underlying DG maps.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09KE](https://stacks.math.columbia.edu/tag/09KE) | `isIso_mappingConeMap_of_isIso` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/MappingConeHomotopyEquivalence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
