# A section of an ample line bundle meets a positive-dimensional smooth locus

Module `StacksFrontier.AlgebraicGeometry.GoodNeighbourhood.AmpleSectionMeetsCurve`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `X → Spec k` be proper over a field, M an ample invertible sheaf on X, and s a global section. If a closed subscheme `T ⊆ X` is smooth of relative dimension r + 1 at some point, for r ∈ ℕ, then `AlgebraicGeometry.GoodNeighbourhood.exists_mem_support_zeroScheme_of_subschemeSmoothAt` gives a point of T in the zero locus of s.

If there were no such point, T would lie inside the affine nonvanishing open of s. The closed immersion would make T affine; properness over k would then make T finite over k. Its discrete point space has dimension zero, contradicting the positive relative dimension of the smooth neighbourhood. Smoothness on all of T is not required.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/GoodNeighbourhood/AmpleSectionMeetsCurve.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
