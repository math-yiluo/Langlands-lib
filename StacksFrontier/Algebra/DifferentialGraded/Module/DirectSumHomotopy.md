# Orthogonality of presented direct sums

Module `StacksFrontier.Algebra.DifferentialGraded.Module.DirectSumHomotopy`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be a DG algebra over a commutative ring, with ring, algebra, modules and index type in one universe. The theorem `DifferentialGradedModule.leftOrthogonal_acyclic_of_directSum` concerns right DG A-modules X_j, T and DG maps i_j : X_j → T. Assume a right A-linear equivalence e : ⨁_j X_j ≃ T on carriers sends the canonical coprojections to the i_j, and that if e(z) is homogeneous of degree n, then every component z_j is of degree n. If each X_j is left orthogonal to the acyclic modules in the homotopy category, so is T.

For any map T → N with N acyclic, glue the null homotopies on the summands by direct sum and precompose with e⁻¹. Compatibility with the i_j transports the componentwise differential; the homogeneity hypothesis makes the glued map have degree −1. The theorem uses a supplied presentation, not a constructed coproduct.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/DirectSumHomotopy.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
