# Eventual first-cohomology vanishing for blowup twists

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalSingularities.BlowUpEventualVanishing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On the maximal-ideal blowup of a Noetherian local ring, a supplied dualizing module ω_X has H¹(X,ω_X(n)) = 0 for all sufficiently large natural n (`exists_isZero_firstCohomology_schemeTwist`). The centre is of finite type (`isFiniteType_centre`) because affine rings of the base are Noetherian. This gives relative ampleness of the degree-one twist. Relative Serre vanishing applies to the coherent dualizing module, and the affine-base comparison gives the corresponding vanishing of first cohomology upstairs.

The module also identifies the nonnegative twists of a module with its tensor products with powers of the blowup twist (`schemeTwistNatIso`) and proves quasi-coherence for the twists of the restriction of a coherent module to the exceptional curve (`isQuasicoherent_curveTwist_pullback`). Eventual vanishing here is separate from vanishing for every nonnegative twist.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalSingularities/BlowUpEventualVanishing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
