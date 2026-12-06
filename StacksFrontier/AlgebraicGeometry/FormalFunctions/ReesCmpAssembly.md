# The additive Rees cohomology comparison

Module `StacksFrontier.AlgebraicGeometry.FormalFunctions.ReesCmpAssembly`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be proper over the spectrum of a ring A, and let I be an ideal of A. On X take a graded module over the sheaf Rees algebra of the extended ideal. Given a quasi-coherent module on its relative spectrum and an identification of its direct image with the coproduct of the nonnegative graded pieces, `reesCmpAddEquiv` compares the direct sum of the degreewise cohomology groups with the cohomology on the relative spectrum, as abelian groups. Properness over the affine base gives quasi-compactness and quasi-separatedness for the coproduct comparison, and the relative spectrum morphism is affine.

When the graded pieces are quasi-coherent and the negative ones are zero, the quasi-coherent module corresponding to the ungraded realization supplies the requisite direct-image isomorphism (`reesCoprodPushforwardIso`). `reesCmpAddEquiv_of` computes the comparison on each graded piece, and `ReesSmulCompatible` states, as a proposition, the compatibility with multiplication by homogeneous Rees elements to which Rees-linearity reduces; the linearity of the assembled comparison is not asserted here.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FormalFunctions/ReesCmpAssembly.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
