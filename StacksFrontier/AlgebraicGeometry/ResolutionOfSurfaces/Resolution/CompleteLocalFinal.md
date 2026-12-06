# Complete local resolution from the rational and Gorenstein steps

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Resolution.CompleteLocalFinal`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file states Tag 0BGN (a Noetherian local normal domain of dimension two, complete for its maximal ideal, has a resolution of its spectrum) and Tag 0BGM (a Noetherian local normal domain of dimension two whose spectrum has a resolution has a resolution by normalized blowups) over premises that remain unproved here, which the statements take as hypotheses.

`exists_isResolution_of_isAdicComplete_of_rational` proves Tag 0BGN granted `h0B4Q` (a regular local Nagata domain of dimension two defines a rational singularity, Tag 0B4Q) and `hrational` (rational singular points of a normal modification of such a complete base have resolutions by normalized blowups). It feeds the assembly of another file with the complete case of Tag 0BGM and the separable and purely inseparable ascent results (Tags 0AXL, 0B4U).

The rational-pass versions, `hasResolutionByNormalizedBlowUps_of_exists_isResolution_of_rationalPass` (Tag 0BGM) and `exists_isResolution_of_isAdicComplete_of_rationalPass` (Tag 0BGN), prove Tag 0B4Q and the rational pass from other files, and take as hypotheses only `h0BBV` (a Gorenstein normal blowup chain for rational singularities with a dualizing complex, Tag 0BBV) and `h0BGE` (a regular blowup chain for Gorenstein rational singularities, Tag 0BGE). The versions `hasResolutionByNormalizedBlowUps_of_exists_isResolution_of_gorensteinChain` and `exists_isResolution_of_isAdicComplete_of_gorensteinChain` supply `h0BGE` by `exists_singularPointBlowupChain_isNormal_isRegular` and keep only `h0BBV`. The Tag 0BGM versions assume an existing resolution and no completeness.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/Resolution/CompleteLocalFinal.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
