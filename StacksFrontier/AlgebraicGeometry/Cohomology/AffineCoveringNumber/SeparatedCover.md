# A cohomology bound from a separated open cover

Module `StacksFrontier.AlgebraicGeometry.Cohomology.AffineCoveringNumber.SeparatedCover`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be quasi-compact and quasi-separated, with a finite cover by quasi-compact separated opens Uᵢ. For each subset I of the cover indices let t be the affine covering number of the corresponding intersection. Set d to the supremum of |I| + t − 1 in the natural numbers, including the empty index subset as in the formula. For quasi-coherent F and p ≥ d, `cohomology_isZero_of_degree_ge_affineCoveringNumber` gives zero degree-p global cohomology of the underlying abelian sheaf, assuming `HasExt.{w}` for sheaves of abelian groups on X. The proof supplies these intersection bounds to the finite-cover Mayer–Vietoris vanishing result.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Cohomology/AffineCoveringNumber/SeparatedCover.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
