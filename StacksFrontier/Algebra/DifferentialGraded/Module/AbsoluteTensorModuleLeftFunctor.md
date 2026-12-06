# Functoriality of the absolute DG tensor in its left variable

Module `StacksFrontier.Algebra.DifferentialGraded.Module.AbsoluteTensorModuleLeftFunctor`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Over a commutative ring R let A and B be DG algebras, and fix N a right DG B-module. `DifferentialGradedModule.absoluteTensorLeftFunctor N` sends a right DG A-module L to L ⊗_R N, with B acting on N, and sends φ : L ⟶ L′ to `absModLeftMap φ N`. On a pure tensor the latter gives φ(x) ⊗ y (`absModLeftMap_tmul`).

Right linearity is checked on pure tensors and grading preservation on the span of homogeneous pure tensors. For x of degree p, the signed differential is d(x) ⊗ y + (−1)ᵖ x ⊗ d(y); φ commutes with d and preserves p, so the map commutes with the differential. The identity and composition laws, `absModLeftMap_id` and `absModLeftMap_comp`, follow by checking them on pure tensors. This is tensoring over R, not over either DG algebra. R, the DG algebras and all modules lie in a single universe. The module docstring also lists a lemma that the Koszul sign operator commutes with degree-preserving maps; it is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/AbsoluteTensorModuleLeftFunctor.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 8 are kept. The 1 left out are not needed by the results for which the extract is made: `DifferentialGradedModule.absKoszulSign_comp`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
