# Extension of complexes and change of coefficients

Module `StacksFrontier.Algebra.Homology.Embedding.ExtendMap`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let F : C → D preserve zero morphisms, between categories with zero objects and zero morphisms. For a complex K and an embedding e of complex shapes, `mapHomologicalComplexExtendIso` identifies extension of F(K) along e with applying F to the extension of K. The degreewise `extendMapXIso` is the identity in the image of e and the unique isomorphism of zero objects outside it. `extendMapXIso_hom_d` checks compatibility with differentials: they are mapped from K inside the image and vanish when either degree is outside.

The results listed in the module docstring as main results (the form of the comparison in degrees of the image of e, its naturality in the complex and the functor, and the commuting square out of a complex concentrated in one degree) are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/Embedding/ExtendMap.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 3 are kept. The 7 left out are not needed by the results for which the extract is made: `HomologicalComplex.extendMapXIso_hom_some`, `HomologicalComplex.extendMap_mapHomologicalComplexExtendIso_f`, `HomologicalComplex.extend_hom_ext`, `HomologicalComplex.mapHomologicalComplexExtendIso_hom_f`, `HomologicalComplex.mapHomologicalComplexExtendIso_inv_naturality`, `HomologicalComplex.mapHomologicalComplexExtendIso_inv_naturality_functor`, `HomologicalComplex.mkHomFromSingle_comp_extendMap_mapHomologicalComplexExtendIso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
