# Resolving rational singular stalks over an excellent base

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Resolution.RationalSingularPointsResolution`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A scheme locally of finite type over a Noetherian affine base admitting a dualizing complex has stalks admitting dualizing complexes (`exists_isDualizingComplex_stalk_of_locallyOfFiniteType`, Tag 0BFR). This follows by passing to an affine neighborhood and then localizing.

The resolution argument for a two-dimensional excellent normal local domain defining a rational singularity and admitting a dualizing complex is `hasResolutionByNormalizedBlowUps_of_isExcellent`; it takes two blowup theorems as hypotheses, `h0BBV` (Tag 0BBV) and `h0BGE` (Tag 0BGE). The first gives a normal chain ending in a Gorenstein scheme. At a remaining singular point the stalk again defines a rational singularity and has dimension two and normal completion; the second theorem resolves that Gorenstein stalk (`hasResolutionByNormalizedBlowUps_stalk_of_isGorensteinLocalRing`; such a point is not the generic point, `ne_genericPoint_of_ringKrullDim_stalk_eq_two`). These local resolutions assemble into a normalized blowup resolution. In particular `hasResolutionByNormalizedBlowUps_stalk_of_definesRationalSingularity` applies the result to a rational singular stalk on a normal modification of a two-dimensional complete Noetherian normal local base, with the two blowup inputs still explicit.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/Resolution/RationalSingularPointsResolution.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
