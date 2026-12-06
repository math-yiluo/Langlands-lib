# Shifting the bimodule variable of the relative DG tensor product

Module `StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleTensorBimoduleShift`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let W be a right DG B-module and let Y be a right DG module over the graded tensor algebra Bᵒᵖ ⊗_R C, read as a DG (B,C)-bimodule. For any integer k, `DifferentialGraded.Bimodule.tensorBimoduleShiftIso` gives W ⊗_B (Y[k]) ≅ (W ⊗_B Y)[k], natural in W (`tensorBimoduleShiftIso_naturality`). On pure tensors with x homogeneous in W of degree p, the comparison multiplies by (−1)ᵏᵖ. This is distinct from the sign-free comparison that shifts the module variable.

The generic `tensorShiftTwistIso` starts with two bimodules N and NS and an isomorphism from the right C-module of NS to the shifted right C-module of N. The isomorphism must carry left multiplication by a degree-m element to the unshifted action multiplied by (−1)ᵐᵏ. The pairing formed with `gradingSignLinearMap` is balanced because moving the left scalar across the tensor changes the degree of x by m; the twist also compensates for the differential sign. It lifts to the comparison homomorphism. The inverse uses the opposite shift and inverse right-module comparison; the inverse identities and naturality are checked on pure tensors.

For the module Y over the graded tensor algebra, restriction to C commutes with shift. The left-action formula in terms of the tensor-algebra action gives the necessary twist by comparing the two homogeneous degrees. The construction uses one universe for the base, algebras and carriers.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/BimoduleTensorBimoduleShift.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
