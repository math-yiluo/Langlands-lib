# Coherence on the relative Rees spectrum

Module `StacksFrontier.AlgebraicGeometry.FormalFunctions.ReesBaseChangeCoherent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `X → Spec A` be a scheme over a commutative ring with `I ⊆ A`. For a graded module `M` over the sheaf Rees algebra of `I·𝒪_X`, assume every graded piece is quasi-coherent, `M` has finite type as a graded module, and the negative-degree pieces are zero. `isFiniteType_reesBaseChangeModule` proves finite type of the module on the relative Rees spectrum corresponding to the direct sum of the pieces. The total module has finite type over the ungraded Rees algebra, and finite type transports across the relative affine equivalence.

If moreover `A` is Noetherian and `X → Spec A` is proper, `isCoherent_reesBaseChangeModule` proves coherence: the relative Rees spectrum is locally Noetherian, and the constructed module is quasi-coherent and of finite type. The consequence for Rees finiteness of cohomology, announced in the module docstring, is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FormalFunctions/ReesBaseChangeCoherent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 2 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.FormalFunctions.isCohomologyReesFiniteOfGradedModule_of_cmp`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
