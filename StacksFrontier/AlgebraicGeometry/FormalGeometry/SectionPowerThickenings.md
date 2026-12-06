# An invertibility instance for scheme modules

Module `StacksFrontier.AlgebraicGeometry.FormalGeometry.SectionPowerThickenings`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a scheme X and `L ∈ X.Modules`, `Stacks.Algebraization.isInvertible_sheafObj_of_isInvertibleModule` regards an invertible module in the sense of `Stacks.Ample.IsInvertibleModule` as invertible in the sense of `AlgebraicGeometry.SheafOfModules.IsInvertible`, for the presheaf of rings written `X.sheaf.obj`. The instance is the given invertibility witness under this spelling of the structure sheaf. The tower of thickenings, its cohomology comparison map and the converse spelling result, announced in the module docstring, are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FormalGeometry/SectionPowerThickenings.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 41 declarations of the source file 1 are kept. The 40 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
