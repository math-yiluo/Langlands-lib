# Right exact functors and cohomology in degree zero

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.DegreeZero`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let G be an additive functor of abelian categories preserving finite colimits. If f is a map of cochain complexes with both complexes zero in positive degrees, `isIso_homologyMap_mapHomologicalComplex_zero` says that an isomorphism on degree-zero cohomology remains an isomorphism after applying G degreewise. In degree zero the outgoing differential has zero target, so cohomology is the cokernel of the incoming differential. Preservation of that cokernel and naturality give the claim. The module docstring announces that the canonical map from the derived to the ordinary tensor product of two module sheaves placed in degree zero is an isomorphism on `H⁰`; that result is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/DegreeZero.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 1 are kept. The 5 left out are not needed by the results for which the extract is made: `Stacks.DerivedTensor.RingedSite.isIso_homologyMap_tensorSingleNatTrans_app`, `Stacks.DerivedTensor.RingedSite.isIso_homologyMap_toTensor_single`, `Stacks.DerivedTensor.RingedSite.tensorSingleNatTrans`, `Stacks.DerivedTensor.RingedSite.toTensorSingleNatTrans`, `Stacks.DerivedTensor.RingedSite.totSingleIso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
