# Rational singularities on a stage dominating a resolution

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Resolution.DominatingStageRational`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : X → Spec A be a resolution over a two-dimensional Noetherian normal local domain and let a normal modification Z → Spec A factor through it. By `definesRationalSingularity_stalk_of_mem_singularLocus` (Step 4 of Tag 0BGM), the local ring at a singular point of Z defines a rational singularity if the stalks of X are Nagata and the supplied rationality theorem for two-dimensional regular Nagata local rings holds (the hypothesis `h0B4Q`, Tag 0B4Q).

The proof passes to the spectrum of the stalk at the image point in X and pulls back Z. This gives a normal modification of the regular local spectrum with the same corresponding local ring on the pullback. The rationality theorem for regular stalks and preservation along this modification (Tag 0BG0) then give rationality on Z. The file also proves that rationality transports along a ring isomorphism (`definesRationalSingularity_of_iso`) and that a scheme mapping to a normal scheme with isomorphisms on all stalks is normal (`isNormal_of_isIso_stalkMap`).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/Resolution/DominatingStageRational.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
