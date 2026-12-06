# Maps of associated sheaves on Proj

Module `StacksFrontier.AlgebraicGeometry.ProjSheafFunctoriality.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For integer-graded modules M and N over a nonnegatively graded commutative ring S, a degree-preserving linear map induces `associatedModuleSheafMap` from the sheaf associated to M on Proj S to that associated to N. It sends sections pointwise by the localized linear map at the homogeneous primes. A section locally represented by m/s maps to the representation φ(m)/s, which retains its required degree because φ preserves the grading. The localized maps are linear and commute with restriction, giving the map of sheaves.

The file also bundles graded modules as `GradedModuleCat`, including the graded scalar action and the chosen decomposition. Its morphisms are degree-preserving linear maps. The sheaf result here constructs the induced map, not a bundled associated-sheaf functor or a standard-open compatibility theorem.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjSheafFunctoriality/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 24 declarations of the source file 16 are kept. The 8 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.ProjSheafFunctoriality.associatedModuleSheafFunctor`, `Stacks.AlgebraicGeometry.ProjSheafFunctoriality.associatedModuleSheafFunctor_map`, `Stacks.AlgebraicGeometry.ProjSheafFunctoriality.associatedModuleSheafFunctor_obj`, `Stacks.AlgebraicGeometry.ProjSheafFunctoriality.associatedModuleSheafMap_comp`, `Stacks.AlgebraicGeometry.ProjSheafFunctoriality.associatedModuleSheafMap_id`, `Stacks.AlgebraicGeometry.ProjSheafFunctoriality.associatedModuleSheafMap_standardOpen`, `Stacks.AlgebraicGeometry.ProjSheafFunctoriality.degreeZeroLocalizedMap`, `Stacks.AlgebraicGeometry.ProjSheafFunctoriality.moduleToFiber_natural`.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
