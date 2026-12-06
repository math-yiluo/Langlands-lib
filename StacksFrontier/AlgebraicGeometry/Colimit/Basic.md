# The affine-section condition for finite-type submodules

Module `StacksFrontier.AlgebraicGeometry.Colimit.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a module sheaf F on a scheme X, `Stacks.AlgebraicGeometry.Tag01PGColimit.AffineSections` means that for every affine open U and `s ∈ F(U)`, there is a finite-type quasi-coherent subobject of F on X whose sections over U contain a preimage of s. The subobject is global even though the section is given only on U. This defines a condition and does not assert that it holds or that the corresponding cocone is colimiting; the colimit results that the module docstring announces are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Colimit/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 1 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.Tag01PGColimit.essentiallySmall_finiteTypeQuasicoherentSubobject`, `Stacks.AlgebraicGeometry.Tag01PGColimit.hasColimitsOfShape_finiteTypeQuasicoherentSubobject`, `Stacks.AlgebraicGeometry.Tag01PGColimit.isColimit_of_affineSections`, `Stacks.AlgebraicGeometry.Tag01PGColimit.nonempty_isColimit_of_affineSections`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
