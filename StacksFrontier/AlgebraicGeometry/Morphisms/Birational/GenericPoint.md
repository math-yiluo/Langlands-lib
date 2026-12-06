# Generic points and residue fields under a birational morphism

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Birational.GenericPoint`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The generic point of an irreducible scheme is maximal in the scheme's specialization order (`isMax_genericPoint`), so its local ring has Krull dimension zero (`ringKrullDim_stalk_genericPoint_eq_zero`). An isomorphism of stalks induces an isomorphism of residue fields (`isIso_residueFieldMap_of_isIso_stalkMap`). Consequently a birational morphism from an integral scheme has zero residue-field transcendence degree at its generic point (`residueFieldTranscendenceDegree_genericPoint_eq_zero`) and zero generic residue-field transcendence degree at every point in the source (`genericResidueFieldTranscendenceDegreeAt_eq_zero`). Between integral schemes it sends the generic point to the generic point (`IsBirational.genericPoint_eq`).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Birational/GenericPoint.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
