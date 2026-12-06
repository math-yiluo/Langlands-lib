# Naturality of the extension-of-scalars tensor complex comparison

Module `StacksFrontier.Algebra.DifferentialGraded.Module.AbsoluteTensorModuleExtTotalNatural`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : R → A be a homomorphism of commutative rings, N a right DG module over the algebra A in degree zero, and L a right DG module over a fixed DG R-algebra A₁. `DifferentialGraded.absExtTensorRightNatIso` identifies, naturally in L, the tensor over A of the scalar extension of L's underlying complex with the component complex of the absolute tensor L ⊗_R N, with its A-module structure.

For φ : L ⟶ L′, `extendScalarsLargeMap` applies base change to the graded map of φ in each degree, and `curriedTensor_extendScalarsLarge_map` identifies the induced map on a summand with that base change tensored with the identity of N^q. On the summand (A ⊗_R Lᵖ) ⊗_A N^q the two routes send (a ⊗ x) ⊗ y to φ(x) ⊗ ay. Tensor induction gives `absExtSummand_naturality`, and the direct-sum injections give `absExtForward_naturality`. The result is an isomorphism of functors from DG A₁-modules to complexes of A-modules, before passing to a derived category. The rings and all modules lie in a single universe.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/AbsoluteTensorModuleExtTotalNatural.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
