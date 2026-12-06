# Reflecting pseudo-coherence by closed pushforward

Module `StacksFrontier.AlgebraicGeometry.PseudoCoherent.SchemeReflect`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let k : Y → Z be a closed immersion for which k_*𝒪_Y, placed in degree zero, is pseudo-coherent. If the pushforward of a derived object A on Y is m-pseudo-coherent, `isPseudoCoherentFrom_of_pushforward_mapDerivedCategory` concludes that A is m-pseudo-coherent. This is the reflection direction of Tag 09VA for schemes, obtained by applying the corresponding result for the underlying closed embedding of ringed spaces. The derived categories are those of `HasDerivedCategory.standard`, made a local instance. The module docstring also announces a form of Tag 09VC built on this result; it is not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 III 1.1.1 | `isPseudoCoherentFrom_of_pushforward_mapDerivedCategory` | Sufficiency clause |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PseudoCoherent/SchemeReflect.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Scheme.Modules.isPseudoCoherentFrom_some_iff_forall_of_fin`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
