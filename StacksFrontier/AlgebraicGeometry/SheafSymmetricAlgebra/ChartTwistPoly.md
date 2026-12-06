# Twists across the free projective-bundle chart comparison

Module `StacksFrontier.AlgebraicGeometry.SheafSymmetricAlgebra.ChartTwistPoly`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The chart comparison identifies the Proj of sections of the free symmetric algebra over U with the Proj of the polynomial ring over Γ(U,O_X). It is induced by the graded chart isomorphism and a reindexing isomorphism. Pulling back the degree-m twist across the comparison gives the degree-m twist on the source, for every integer m (`nonempty_pullback_chartIsoProjPoly_hom_twistingSheaf`, stated as `Nonempty` of an isomorphism); it is proved by applying, to each of the two graded isomorphisms, the comparison of twists along `Proj.map` of a surjection from a ring generated in degree one. The same result holds in the opposite direction by pullback along the inverse scheme isomorphism (`nonempty_pullback_chartIsoProjPoly_inv_twistingSheaf`, via the general `nonempty_pullback_inv_of_pullback_hom`). These are comparisons of chart twists, not a comparison of globally glued twists.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SheafSymmetricAlgebra/ChartTwistPoly.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
