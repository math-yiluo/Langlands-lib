# The underlying unbundled DG algebra

Module `StacksFrontier.Algebra.DifferentialGraded.Module.PropertyPGeneral`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a bundled DG algebra A over a commutative ring R, whose carrier may lie in a universe v other than that of R, `DifferentialGradedModule.General.Unbundled.algebra` is the unbundled DG algebra (`Stacks.DifferentialGraded.DGAlgebra`) with the same carrier, grading and differential. For an unbundled DG module M over that algebra, the instance `General.Unbundled.moduleOp` reads its right action as a module structure over the opposite ring of the carrier of A. This is the same action under the definitional identification of carriers. The module docstring also describes direct sums of shifts, property-(P) filtrations, a quasi-isomorphism criterion and the existence of property-(P) resolutions at independent universes; they are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/PropertyPGeneral.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 45 declarations of the source file 2 are kept. The 43 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
