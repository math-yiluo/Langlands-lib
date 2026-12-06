# Support of the structure sheaf

Module `StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.MinimalSupport`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`mem_supp_structureSheaf` shows that every point x of a scheme belongs to the stalkwise support `SheafOfModules.supp` of 𝒪_X as a module over itself. The germs of 1 and 0 are distinct: equality would hold on an open neighbourhood and hence in the local ring 𝒪_{X,x}, contradicting its nontriviality. Thus the stalk is nonzero at every point. No finiteness or Noetherian hypothesis is needed. The results announced in the module docstring, that minimal points of the support and generic points of irreducible components are (weakly) associated, are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Divisors/AssociatedPoints/MinimalSupport.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 1 are kept. The 5 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.exists_affineOpen_minimal_mem_support_sections`, `AlgebraicGeometry.mem_associatedPoints_of_mem_supp_of_specialization`, `AlgebraicGeometry.mem_schemeAssociatedPoints_of_isGenericPoint_irreducibleComponent`, `AlgebraicGeometry.mem_weaklyAssociatedPointsOfScheme_of_isGenericPoint_irreducibleComponent`, `AlgebraicGeometry.mem_weaklyAssociatedPoints_of_mem_supp_of_specializes`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
