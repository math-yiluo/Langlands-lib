# Lipman's equivalence with the Gorenstein step as input

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Resolution.Lipman`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an integral Noetherian surface with finite normalization and finitely many singular points on that normalization, local resolutions by normalized blowups of the completed singular stalks globalize when those completions are normal (`hasResolutionByNormalizedBlowUps_of_adicCompletion_stalks`). At a singular point of a normal locally Noetherian scheme of dimension at most two, the completed stalk has dimension two (`ringKrullDim_adicCompletion_stalk_eq_two_of_mem_singularLocus`). Completion descent first supplies a normalized blowup resolution over each local spectrum; the local chains then assemble globally.

For a two-dimensional integral Noetherian scheme, `tfae_exists_isAlteration_isRegular_of_gorensteinChain` (Lipman's theorem, Tag 0BGP) gives the four-way equivalence of regular alterations, ordinary resolutions, normalized-blowup resolutions, and finite normalization with finitely many singular points having normal completed local rings. The statement takes as hypothesis `h0BBV`, the existence of Gorenstein blowup chains for rational surface singularities with a dualizing complex (Tag 0BBV); it enters the implication from the last condition, the other implications coming from another file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 7.9.6 | `hasResolutionByNormalizedBlowUps_of_adicCompletion_stalks` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/Resolution/Lipman.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
