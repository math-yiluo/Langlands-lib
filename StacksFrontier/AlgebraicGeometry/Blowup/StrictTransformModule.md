# The module on the strict-transform scheme

Module `StacksFrontier.AlgebraicGeometry.Blowup.StrictTransformModule`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For f : X ⟶ S and ideal sheaf data ℐ on S, `Stacks.Blowup.strictTransformMap` is the structure morphism of the strict transform X' of X over the blowup S' of S in ℐ: the closed immersion of X' into X ×_S S' followed by the projection to S'. For a module ℱ on X, `strictTransformModule f ℐ ℱ` is the strict transform of ℱ, a module on X ×_S S', pulled back along that closed immersion to a module on X'.

`IsAdmissibleBlowup.isProper` proves that a U-admissible blowup g : X' ⟶ X is proper, with no hypothesis beyond admissibility. The finite presentation of the centre's closed immersion, which is part of admissibility, gives finite generation of the centre's ideals (`Stacks.Flatness.finitePresentation_subschemeι_iff`), and `IsAdmissibleBlowup.isProper_of_fg` concludes.

The module docstring also announces the projection X' ⟶ X, the quasi-coherence of the strict transform of a quasi-coherent module and the existence of U-admissible blowups; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/StrictTransformModule.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 3 are kept. The 7 left out are not needed by the results for which the extract is made: `Stacks.Blowup.finitePresentation_subschemeι_top`, `Stacks.Blowup.isAdmissibleBlowup_blowUpToBase_top`, `Stacks.Blowup.isRetrocompact_compl_exceptionalPullbackSet`, `Stacks.Blowup.strictTransformModule_isQuasicoherent`, `Stacks.Blowup.strictTransformSheaf_isQuasicoherent`, `Stacks.Blowup.strictTransformToSource`, `Stacks.Blowup.strictTransformToSource_comp`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
