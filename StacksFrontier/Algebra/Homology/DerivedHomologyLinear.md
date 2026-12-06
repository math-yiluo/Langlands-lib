# Linearity of homology on complexes and in the derived category

Module `StacksFrontier.Algebra.Homology.DerivedHomologyLinear`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an R-linear preadditive category with homology over a ring R, `homologyMap_smul` says that a scalar multiple of a map of homological complexes induces the corresponding scalar multiple in each homology degree. It follows by computing homology on the short complex at that degree. Hence `homologyFunctor_linear` gives linearity on complexes. If the category is abelian with a chosen derived category, `derivedHomologyFunctor_linear` descends this property along the linear localization of integer cochain complexes, using `liftingHomologyFunctor`.

The naturality of the connecting map of the homology sequence in the triangle, announced in the module docstring, is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/DerivedHomologyLinear.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 4 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.HomologyLinear.derivedHomologyMap_smul`, `Stacks.HomologyLinear.homologySequenceδ_naturality`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
