# Coproducts of module presheaves and sheaves indexed by a small type

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.QuasicoherentGradedCoprod`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For rings and module sections in universe `u` and an index type `ι` with `Small.{u} ι`, `presheafOfModules_hasColimitsOfShape_discrete` supplies coproducts of module presheaves from coproducts of abelian groups. The instances `sheafOfModules_hasColimitsOfShape_discrete` and `sheafOfModules_hasColimit_discrete` give the analogous existence for module sheaves under weak sheafification of abelian groups and the local-bijectivity characterization of maps inverted by sheafification.

For a family `P` of module sheaves with coproduct, `SheafOfModules.sigmaShrinkIso` identifies the coproduct reindexed over `Shrink.{u} ι` with the original coproduct. It is induced by the equivalence of index types, with identity isomorphisms on the summands. The module docstring also describes quasi-coherence results, which are not stated here.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/QuasicoherentGradedCoprod.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 4 are kept. The 6 left out are not needed by the results for which the extract is made: `SheafOfModules.QuasicoherentData.coprodOfSmall`, `SheafOfModules.TensorExteriorSymmetricAlgebras.isQuasicoherent_exteriorAlgebraSheaf`, `SheafOfModules.TensorExteriorSymmetricAlgebras.isQuasicoherent_symmetricAlgebraSheaf`, `SheafOfModules.TensorExteriorSymmetricAlgebras.isQuasicoherent_tensorAlgebraSheaf`, `SheafOfModules.isQuasicoherent_coprod_of_small`, `SheafOfModules.overSigmaIso`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
