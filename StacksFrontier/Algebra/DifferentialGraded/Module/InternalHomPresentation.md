# Comparison of internal Hom presentations

Module `StacksFrontier.Algebra.DifferentialGraded.Module.InternalHomPresentation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A, B be differential graded algebras over a commutative ring R, in the same universe as the modules, let N, P be right differential graded B-modules and let N carry a compatible left A-action. Two presentations H, H′ of the same differential graded internal Hom Hom^•_B(N, P) (`DifferentialGradedModule.HomModuleData`) each identify their graded pieces with the homogeneous maps of the corresponding degree. `DifferentialGradedModule.HomModuleData.compare` is the canonical isomorphism of right differential graded A-modules matching those identifications. Its underlying map `compareLinearMap` is assembled from the degreewise comparisons `compareGraded` using the direct sum decomposition. The differential compatibility follows from the presentations’ differential formulas, and compatibility with the right action is verified on values at homogeneous inputs, which determine a homogeneous map (`DifferentialGradedModule.homogeneousMap_ext`). This gives the homomorphism `compareHom`, which matches the two identifications (`compareHom_homogeneousEquiv`).

`compareHom_unique` is the corresponding uniqueness statement for a homomorphism. Composites match the same identifications, so `compareHom_comp` gives compatibility with composition through an intermediate presentation, and `compareHom_self` gives the identity; these make `compare`, with forward map compareHom H H′ and inverse compareHom H′ H, an isomorphism.

The module docstring states the characterizing property, uniqueness, reflexivity and transitivity for the isomorphism `compare` under other names; in this file they are stated for `compareHom`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/InternalHomPresentation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 21 declarations of the source file 18 are kept. The 3 left out are not needed by the results for which the extract is made: `DifferentialGradedModule.HomModuleData.compare_homogeneousEquiv`, `DifferentialGradedModule.HomModuleData.compare_self`, `DifferentialGradedModule.HomModuleData.compare_trans`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
