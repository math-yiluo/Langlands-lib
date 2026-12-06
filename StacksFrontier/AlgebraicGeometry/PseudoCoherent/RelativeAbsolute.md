# Relative and absolute pseudo-coherence over a pseudo-coherent morphism

Module `StacksFrontier.AlgebraicGeometry.PseudoCoherent.RelativeAbsolute`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a pseudo-coherent morphism P → S, `isPseudoCoherentFrom_iff_of_pseudoCoherent` identifies relative degree-m pseudo-coherence of a derived module sheaf on P with its absolute degree-m pseudo-coherence. In a compatible affine factorization through a closed immersion into affine space, pseudo-coherence of the morphism gives pseudo-coherence of the pushed-forward local structure sheaf (`isPseudoCoherent_pushforward_unit_of_pseudoCoherent`). The closed-immersion comparison can then be applied in both directions and the result checked locally.

`derivedPushforwardRelative_iff_pseudoCoherentFrom` specializes this to the derived pushforward of an object along X → P when P → S is flat and locally of finite presentation, such a morphism being pseudo-coherent; no hypothesis on X → P is needed.

The module docstring also announces the all-degrees form for a flat, locally finitely presented morphism (Stacks 0DII); that result is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09UU](https://stacks.math.columbia.edu/tag/09UU) | `derivedPushforwardRelative_iff_pseudoCoherentFrom` | the equivalence of clauses (2) and (3) |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 III 1.11 | `isPseudoCoherentFrom_iff_of_pseudoCoherent` | (b), special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PseudoCoherent/RelativeAbsolute.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 3 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Scheme.Hom.isPseudoCoherent_iff_of_flat_of_locallyOfFinitePresentation`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
