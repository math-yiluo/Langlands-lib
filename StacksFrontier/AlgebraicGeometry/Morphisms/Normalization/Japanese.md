# The finite-morphism property

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.Japanese`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`finiteProp` is finiteness of a morphism of schemes (`IsFinite`), packaged as a `MorphismProperty Scheme`. The file defines nothing else.

The finiteness of the normalization of an integral Japanese scheme that the module docstring announces is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Normalization/Japanese.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 1 are kept. The 4 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.hasAffineProperty_finiteProp`, `AlgebraicGeometry.japanese_fractionField_integralClosure_finite`, `AlgebraicGeometry.normalization_isFinite`, `AlgebraicGeometry.normalization_restrict_isFinite_of_isJapanese`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
