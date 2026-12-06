# Rees-linearity of the cohomology comparison

Module `StacksFrontier.AlgebraicGeometry.FormalFunctions.ReesSmulCompatible`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For X proper over Spec A, take a graded module over the Rees algebra sheaf with quasi-coherent pieces and zero negative pieces. The additive cohomology comparison commutes with multiplication by homogeneous Rees elements. On the source, such multiplication maps one graded piece to a shifted piece; under the affine relative spectrum it is the direct image of multiplication by the corresponding scalar on the sheaf upstairs (`reesSmulCompatible`, for the identification `reesCoprodPushforwardIso`). Naturality of the cohomology comparisons transports that identity. Additivity extends it from homogeneous elements to all Rees elements (`reesCmpAddEquiv_smul`).

Thus `reesCmp` is a Rees-linear equivalence from the direct sum of degreewise cohomology to the cohomology of the corresponding sheaf on the relative spectrum. If A is Noetherian and the graded module is of finite type, coherence upstairs and proper cohomological finiteness give finiteness of this Rees module (`isCohomologyReesFiniteOfGradedModule`). This is the finiteness input for formal functions at one graded module, not the completion comparison.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FormalFunctions/ReesSmulCompatible.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
