# Assembling a resolution from its singular local rings

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Resolution.CompleteLocalAssembly`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X → Spec A be a normal modification over a two-dimensional Noetherian domain. If X has finitely many singular points and the spectrum of each singular stalk has a resolution by normalized blowups, then Spec A has a resolution (`exists_isResolution_of_isModification_of_singularLocus`). The proof transports the local conditions to the normalization of X, which is isomorphic to X, globalizes the local blowup chains, and composes with the given modification.

The file also shows that a modification of a locally Noetherian integral scheme has the same dimension as its target (`topologicalKrullDim_eq_of_isModification`), transports singular points along isomorphisms of schemes (`mem_singularLocus_iff_of_isIso`), and normalized blowup chains (`NormalizedBlowUpChain.exists_of_iso`) and resolutions by normalized blowups (`HasResolutionByNormalizedBlowUps.of_iso`, onto a locally Noetherian scheme) along isomorphisms of normal schemes, and shows that a rational singularity satisfies the uniform reduction bound with length zero (`isReductionToRationalSingularitiesPossible_of_definesRationalSingularity`).

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 X 1.4 | `topologicalKrullDim_eq_of_isModification` | (iv), special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/Resolution/CompleteLocalAssembly.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
