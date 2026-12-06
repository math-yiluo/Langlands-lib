# Elementary fibrations under a source isomorphism

Module `StacksFrontier.AlgebraicGeometry.GoodNeighbourhood.DenseElementaryFibration`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

If `f : U → S` is an elementary fibration and `φ : U′ ≅ U` is an isomorphism, `AlgebraicGeometry.IsElementaryFibration.precomp_iso` proves that `f ∘ φ` is an elementary fibration. Precompose the open immersion into the compactification with φ and keep the compactification and boundary: surjectivity of φ gives the same open image and hence the same reduced complement. The existence result from a generic elementary fibration, described in the module docstring, is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/GoodNeighbourhood/DenseElementaryFibration.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.exists_dense_isElementaryFibration_of_genericFibre`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
