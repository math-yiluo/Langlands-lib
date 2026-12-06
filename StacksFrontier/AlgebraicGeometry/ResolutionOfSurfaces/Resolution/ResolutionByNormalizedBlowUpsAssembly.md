# Assembling a normalized blowup resolution from a dominating stage

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Resolution.ResolutionByNormalizedBlowUpsAssembly`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be a complete two-dimensional Noetherian normal local domain and `f : X ⟶ Spec A` a resolution of singularities. `AlgebraicGeometry.hasResolutionByNormalizedBlowUps_of_isResolution_of_isAdicComplete` assumes that for every normal modification `Z ⟶ Spec A` factoring through `f`, the spectrum of the local ring of `Z` at each singular point has a resolution by normalized blowups (`hlocal`), and concludes that Spec A has a resolution by normalized blowups. The proof dominates `f` by a chain of normalized blowups (Tag 0BBT), whose normal endpoint has finitely many singular points; the assumed local resolutions globalize over it, and composing chains gives the resolution of the base. Its dimension is computed by `AlgebraicGeometry.topologicalKrullDim_eq_of_isModification_spec`: a modification of the spectrum of a Noetherian domain has the Krull dimension of the ring.

`AlgebraicGeometry.hasResolutionByNormalizedBlowUps_of_isResolution_of_isAdicComplete_of_rational` takes as hypothesis `h0B4Q` that every two-dimensional regular local Nagata domain defines a rational singularity, uses it to show that the singular local rings of the dominating stage define rational singularities, and so needs local resolutions (for every normal modification of Spec A) only at stalks defining rational singularities. `AlgebraicGeometry.hasResolutionByNormalizedBlowUps_of_isResolution_of_rational` reduces a two-dimensional Noetherian normal local domain whose spectrum has some resolution of singularities to the complete case, with `h0B4Q` and that rational local input over every complete such base still assumed.

The module docstring also lists a version over a non-complete base with the unrestricted local hypothesis, which is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/Resolution/ResolutionByNormalizedBlowUpsAssembly.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 4 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.hasResolutionByNormalizedBlowUps_of_isResolution_of_local`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
