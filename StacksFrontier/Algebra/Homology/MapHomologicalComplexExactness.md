# Exactness, opcycles and augmentations under additive functors

Module `StacksFrontier.Algebra.Homology.MapHomologicalComplexExactness`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For preadditive source and target, `ExactAt.map` takes exactness of a homological complex at a degree to exactness after an additive homology-preserving functor. When both categories have homology, for such a functor F, `mapHomologicalComplexOpcyclesFunctorIso` identifies taking opcycles in a fixed degree after F with applying F to the opcycles, naturally in the complex, by the comparison on the short complex in that degree. Given an augmentation f : X → K⁰ of a natural-number-indexed cochain complex with d⁰f = 0, `map_augment_w` gives the same relation after any additive functor. `mapHomologicalComplexAugmentIso` identifies the image of the augmented complex with the augmentation of the image, with identity components. The module docstring also announces that a faithful such functor detects exactness and acyclicity, and a quasi-isomorphism criterion for natural transformations; neither is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/MapHomologicalComplexExactness.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 5 are kept. The 4 left out are not needed by the results for which the extract is made: `HomologicalComplex.acyclic_map_iff_of_preservesHomology`, `HomologicalComplex.exactAt_map_iff_of_preservesHomology`, `HomologicalComplex.quasiIsoAt_mapNatTrans_app`, `HomologicalComplex.quasiIso_mapNatTrans_app`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
