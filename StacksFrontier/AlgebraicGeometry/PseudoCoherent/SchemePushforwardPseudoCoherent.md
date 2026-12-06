# Preserving pseudo-coherence by closed pushforward

Module `StacksFrontier.AlgebraicGeometry.PseudoCoherent.SchemePushforwardPseudoCoherent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a closed immersion k : Y → Z, suppose k_*𝒪_Y in degree zero is pseudo-coherent. `isPseudoCoherentFrom_pushforward_mapDerivedCategory` proves that m-pseudo-coherence of a derived module sheaf on Y implies m-pseudo-coherence of its pushforward on Z. This is the preservation direction of Tag 09VA, obtained from the corresponding closed-embedding result for ringed spaces.

`IsPseudoCoherentFromAfterPushforward.comp` applies this to two closed immersions i followed by k: if the pushforward along i is m-pseudo-coherent and k satisfies the structure-sheaf hypothesis, so is the pushforward along the composite. The composite pushforward comparison identifies the iterated pushforward with the one-step pushforward.

The derived categories are those of `HasDerivedCategory.standard`, made a local instance. The module docstring also announces the first paragraph of the proof of Tag 09VD and a form of Tag 09VC; these are not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 III 1.1.1 | `isPseudoCoherentFrom_pushforward_mapDerivedCategory` | Necessity clause |
| SGA | 6 III 2.5 | `isPseudoCoherentFrom_pushforward_mapDerivedCategory` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PseudoCoherent/SchemePushforwardPseudoCoherent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 2 are kept. The 3 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Scheme.Modules.exists_isPseudoCoherentFromAfterPushforward_of_affineOpen`, `AlgebraicGeometry.Scheme.Modules.exists_isPseudoCoherentFromAfterPushforward_of_comp`, `AlgebraicGeometry.Scheme.Modules.isPseudoCoherentFrom_some_iff_forall_of_reflect_fin`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
