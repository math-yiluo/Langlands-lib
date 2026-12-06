# The absolute tensor product of two right DG modules

Module `StacksFrontier.Algebra.DifferentialGraded.Module.AbsoluteTensorModule`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A and B be DG algebras over a commutative ring R, all in the universe of R, L a right DG A-module, and N a right DG B-module. `DifferentialGradedModule.absoluteTensorModule L N` is the right DG B-module on L ⊗_R N, with differential `absModDifferential`. The B-action is on the second factor (`absModRightModule`, `absMod_smul_tmul`); the left factor contributes its grading and differential, not its A-action.

`absModGrading` in degree n is the span of homogeneous tensors of bidegrees (p,q) with p+q=n. `absModTotalEquiv` distributes tensor product over the two direct sums and regroups by total degree; `absModComponentEquiv` identifies a grouped component with its span, giving `absModDecomposition`. For b of degree p, `absModDifferential_tmul` computes d(b ⊗ a) = d_L b ⊗ a + (−1)ᵖ b ⊗ d_N a.

The differential raises degree, and its square vanishes by cancellation of the mixed terms on homogeneous tensors. The right Leibniz identity follows from the equation for N and extension by span induction (`absMod_leibniz`). The tensor is over R, not balanced over A or B.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/AbsoluteTensorModule.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
