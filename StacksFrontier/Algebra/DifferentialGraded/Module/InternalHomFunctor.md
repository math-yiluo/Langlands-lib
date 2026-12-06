# The differential graded internal Hom functor

Module `StacksFrontier.Algebra.DifferentialGraded.Module.InternalHomFunctor`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A, B be differential graded algebras over a commutative ring R, in the same universe as the modules, and fix a differential graded right B-module N with a compatible left A-action. The value at P is a chosen presentation of Hom^•_B(N, P) as a right differential graded A-module, `DifferentialGradedModule.homModulePresentation`, taken from `shiftHomModuleIso` with shift 0. A homogeneous map P → Q of degree n acts by postcomposition from Hom into P to Hom into Q (`homogeneousMapPostcompₗ` on each degree). The construction extends from the homogeneous components to the whole module by its graded direct sum decomposition (`homPostcomp`), and raises degrees by n (`homPostcomp_mem`). The compatibility of the presentations with the right A-action supplies right-linearity (`homPostcomp_op_smul`), giving the degree-n homogeneous map `homPostcompHomogeneousMap`. The functor laws come from additivity and R-linearity in the map (`homPostcomp_add`, `homPostcomp_smul`), the presentations' compatibility with the differential, and associativity and unitality of composition of homogeneous maps.

`HomDGFunctorData` records presentations of the values, a differential graded functor whose value at P is the module of the presentation, and the postcomposition formula relating its action to those presentations; that formula is a heterogeneous equality. `homDGFunctorData` constructs it. The induced `homModuleFunctor` and `homHomotopyCategoryFunctor` are the functor's `DGCategory.DGFunctor.onComp` and `DGCategory.DGFunctor.onK` conjugated by the equivalences `dgCategoryCompEquivalence` and `homotopyCategoryEquivalence`, so their compatibility with the internal Hom holds up to natural isomorphism rather than on the nose.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0FQQ](https://stacks.math.columbia.edu/tag/0FQQ) | `homDGFunctorData` | the DG functor |
| [0FQQ](https://stacks.math.columbia.edu/tag/0FQQ) | `homModuleFunctor` | the functor on DG modules |
| [09LG](https://stacks.math.columbia.edu/tag/09LG) | `homModuleFunctor` | the induced functor `Mod_(B,d) → Mod_(A,d)` |
| [0FQQ](https://stacks.math.columbia.edu/tag/0FQQ) | `homHomotopyCategoryFunctor` | the functor on homotopy categories |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/InternalHomFunctor.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
