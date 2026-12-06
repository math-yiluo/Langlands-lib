# The sheaf condition for the structure ring presheaf

Module `StacksFrontier.AlgebraicGeometry.TensorPowerDivision.IntegerLaurent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a scheme X, `Stacks.TensorPowerDivision.hStruct` abbreviates the sheaf condition for its structure presheaf of rings, expressed on the site of opens with the open-cover Grothendieck topology. It is the structure-sheaf theorem in the spelling `structureRingPresheaf`. It imposes no condition on a module or its tensor powers. The module docstring announces that the product of global sections of integer tensor powers is the Laurent multiplication; none of those results is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/TensorPowerDivision/IntegerLaurent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 1 are kept. The 7 left out are not needed by the results for which the extract is made: `Stacks.TensorPowerDivision.intMulMap_app_globalSection`, `Stacks.TensorPowerDivision.intMulMap_val_app`, `Stacks.TensorPowerDivision.intMulSections_eq_mulBilinear`, `Stacks.TensorPowerDivision.intMulSections_intPowReindex`, `Stacks.TensorPowerDivision.intPowReindex_trans`, `Stacks.TensorPowerDivision.monoidalMulIso_whiskerRight_val_app`, `Stacks.TensorPowerDivision.schemeStacksIsInvertible`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
