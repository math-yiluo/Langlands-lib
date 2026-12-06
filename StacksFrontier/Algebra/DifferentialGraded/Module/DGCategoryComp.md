# Closed degree-zero maps and DG module homomorphisms

Module `StacksFrontier.Algebra.DifferentialGraded.Module.DGCategoryComp`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a DG algebra A over a commutative ring R, `DifferentialGradedModule.homOfCocycle` and `cocycleOfHom` identify closed degree-zero homogeneous maps with morphisms of right DG A-modules. In degree zero the differential of f is d_M f − f d_L, so closedness is commutation with differentials. Both translations preserve the underlying linear map, giving functors `compToModules` and `modulesToComp` with identity unit and counit on objects; together they form the equivalence `compModulesEquivalence`. `dgCategoryCompEquivalence` packages the equivalence with the object and map formulas. The morphisms are closed maps, not their classes modulo homotopy.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09LC](https://stacks.math.columbia.edu/tag/09LC) | `dgCategoryCompEquivalence` | category_of_complexes |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/DGCategoryComp.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
