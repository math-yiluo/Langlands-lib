# Linearity of homology

Module `StacksFrontier.Algebra.Homology.HomologyFunctorLinear`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let R be a semiring and C an R-linear preadditive category with homology. For every complex shape c and degree n, the instance `HomologicalComplex.homologyFunctor_linear` makes the homology functor Hₙ : `HomologicalComplex C c` ⥤ C R-linear. The scalar compatibility Hₙ(r • f) = r • Hₙ(f) follows by applying scalar compatibility of the homology map of a short complex to the three-term short complex at n.

The statement listed in the module docstring that multiplication by a scalar on a complex induces multiplication by that scalar on its homology is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/HomologyFunctorLinear.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `HomologicalComplex.homologyMap_smul_id_of_linear`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
