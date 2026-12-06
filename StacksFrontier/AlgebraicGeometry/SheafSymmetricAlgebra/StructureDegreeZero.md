# Surjectivity onto degree zero for the sheaf symmetric algebra

Module `StacksFrontier.AlgebraicGeometry.SheafSymmetricAlgebra.StructureDegreeZero`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a quasi-coherent module E with quasi-coherent pieces of its graded symmetric algebra as in `IsQuasicoherentPieces`, the structure map from functions on any affine open to the degree-zero part of the sections of that algebra (`strZeroSheaf`) is surjective (`surjective_strZeroSheaf`). Each degree-zero element has a representative in the image of the structure map on the full graded ring; corestricting that map to degree zero does not change the representative. This result asserts surjectivity, not an isomorphism.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SheafSymmetricAlgebra/StructureDegreeZero.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
