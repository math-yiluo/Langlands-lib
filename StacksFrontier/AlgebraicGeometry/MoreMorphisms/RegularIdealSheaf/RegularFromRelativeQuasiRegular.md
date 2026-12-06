# Recovering regularity from the relative quasi-regular conclusion

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.RegularIdealSheaf.RegularFromRelativeQuasiRegular`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`statement063W_of_exists_isRelativeQuasiRegularImmersion` proves `Statement063W` (Tag 063W, in the form that asks, on a neighbourhood U of the point, both for a relative quasi-regular immersion over the base and for a regular immersion) from its relative quasi-regular half, which it takes as the hypothesis `h`. That hypothesis says: for f : X → S flat and locally of finite presentation, a closed subscheme T with T → X locally of finite presentation, and a point x of T at which T → S is flat and near which the fibre immersion is quasi-regular, there is an open U ∋ x such that T ∩ U → U is a relative quasi-regular immersion over S. Since U → S is again flat and locally of finite presentation, `isRegularImmersion_of_isRelativeQuasiRegularImmersion` (Tag 063U) gives the regular immersion on the same U. The relative quasi-regular half is an input here, not proved.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/RegularIdealSheaf/RegularFromRelativeQuasiRegular.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
