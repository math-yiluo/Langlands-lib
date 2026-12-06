# Pullback of modules along an open inclusion is restriction

Module `StacksFrontier.AlgebraicGeometry.Conormal.RestrictPullback`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an open subspace of a ringed space `X`, `moduleRestrictData` records the inclusion of its opens and the identification of the structure sheaves there. `moduleRestrict` is restriction of modules along this data. The adjunction on opens `restrictOpensAdjunction` (image ⊣ preimage) and the compatibility of the structure maps give `moduleRestrictAdjunction`, with restriction left adjoint to pushforward along the open inclusion, as an instance of Mathlib's `SheafOfModules.pushforwardPushforwardAdj`.

`modulePullbackRestrictIso` identifies pullback along the inclusion with restriction, by uniqueness of the left adjoint to pushforward. Restriction preserves finite limits because limits of module sheaves are computed sectionwise and restriction only changes the indexing opens. The instance `modulePullback_ofRestrict_preservesFiniteLimits` transports this to pullback.

The file also gives compatibility of iterated restrictions of sections along ringed-space morphisms and the commuting square obtained by restricting a morphism to an open and its inverse image (`restrictHom_comp_ofRestrict`). These are the restriction and left-exactness inputs for later conormal calculations. The base-change square `(i^*M)|_V ≅ (i|_V)^*(M|_U)` of the module docstring's title, and the statements that pullback along an open immersion is a localization, are not in the file. Ringed spaces are taken in `RingedSpace.{u, u}`.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 IV 13.4 | `moduleRestrictAdjunction` | special case |
| SGA | 4 Vbis 1.3.6 | `moduleRestrictAdjunction` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Conormal/RestrictPullback.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 35 declarations of the source file 12 are kept. The 23 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
