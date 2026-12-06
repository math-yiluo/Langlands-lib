# Right duals of compact quasi-coherent complexes

Module `StacksFrontier.AlgebraicGeometry.Duality.DerivedTilde.QuasiCoherentCompactDualizable`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

If Y is a quasi-compact quasi-separated scheme and K is compact in D_QCoh(Y), `Stacks.Duality.nonempty_hasRightDual_of_isCompactObject` gives a right dual for the monoidal structure with derived tensor product. Compactness gives perfectness. In the standard model, `Stacks.Duality.exists_isPerfect_exactPairing_derivedMonoidal` pairs a perfect complex on a ringed space with its perfect derived dual Rℋom(K,𝒪). `Stacks.Duality.isPerfect_modelEquiv_functor_obj_iff` proves invariance of perfectness by representing the derived object by the same complex in both models. The monoidal comparison transports the exact pairing to the locally small model. The transported dual has quasi-coherent cohomology because it is perfect, so the pairing restricts to the full monoidal subcategory.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/DerivedTilde/QuasiCoherentCompactDualizable.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
