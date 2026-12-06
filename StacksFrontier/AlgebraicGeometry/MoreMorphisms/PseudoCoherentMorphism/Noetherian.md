# Pseudo-coherence over a locally Noetherian base

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.PseudoCoherentMorphism.Noetherian`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For S locally Noetherian, `pseudoCoherent_iff_locallyOfFiniteType` proves that a morphism f : X → S is pseudo-coherent if and only if it is locally of finite type (Tag 0684). One implication uses that pseudo-coherent morphisms are locally of finite type. For the reverse, the sections on each affine open of S form a Noetherian ring. The section maps on compatible affine opens are finite type, so the affine criterion applies using `RingHom.PseudoCoherent.of_finiteType`, the ring-map form of Tag 067I.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0684](https://stacks.math.columbia.edu/tag/0684) | `pseudoCoherent_iff_locallyOfFiniteType` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 III 1.3 | `pseudoCoherent_iff_locallyOfFiniteType` | loc. noetherian case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/PseudoCoherentMorphism/Noetherian.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
