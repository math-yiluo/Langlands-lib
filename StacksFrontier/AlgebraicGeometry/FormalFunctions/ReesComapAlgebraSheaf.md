# Constructing the pullback map of Rees algebra sheaves

Module `StacksFrontier.AlgebraicGeometry.FormalFunctions.ReesComapAlgebraSheaf`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism `g : Z → Y` and an ideal sheaf `K` on `Y`, the inverse images `Kⁿ → g_*((K𝒪_Z)ⁿ)` of the Rees pieces are additive and compatible with unit and multiplication. Adding over homogeneous components gives, over each open of `Y`, a ring map `reesComapTotalHom` compatible with the structure maps from the base ring.

For `Y` affine, the affine description of quasi-coherent algebra sheaves turns the map on global sections into `reesComapAlgebraHom`, a map into the pushforward of the target Rees sheaf. Its adjoint transpose, `reesComapPullbackHom`, maps the algebra pullback of the source Rees sheaf into the Rees sheaf of the extended ideal. The adjunction identity computes the map on pullback generators. There is a specialization for a map to the spectrum of a ring carrying an ideal. This constructs the map without a flatness assumption; local surjectivity is a separate result. The consequence for Rees finiteness of cohomology granted local surjectivity, announced in the module docstring, is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FormalFunctions/ReesComapAlgebraSheaf.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 19 declarations of the source file 17 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.FormalFunctions.isCohomologyReesFiniteOfGradedModule_of_isLocallySurjective`, `Stacks.GradedAlgebra.totalRingHomOfPieces_incl`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
