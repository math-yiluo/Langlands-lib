# Relative dimension of affine space and smooth composites

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.FiniteOverSmooth.AffineSpaceSmooth`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`AlgebraicGeometry.smoothOfRelativeDimension_specMap_C` shows affine n-space over Spec A is smooth of relative dimension n for every commutative ring A: the polynomial algebra is standard smooth of that relative dimension, using its variables and no relations. `SmoothOfRelativeDimension.comp_relativeDimension_zero` preserves the dimension on postcomposition with a smooth map of relative dimension zero. `SmoothOfRelativeDimension.etale_comp` preserves it on precomposition with an étale map. Both follow from addition of relative dimensions under smooth composition.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/FiniteOverSmooth/AffineSpaceSmooth.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
