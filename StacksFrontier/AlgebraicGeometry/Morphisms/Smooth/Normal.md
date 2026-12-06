# Smooth morphisms are normal

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.Normal`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A smooth morphism is normal at every point (`AlgebraicGeometry.Scheme.Hom.isNormal_of_smooth`). Smoothness implies flatness, and its fibres are smooth over their residue fields because smoothness is stable under base change. Those fibres are geometrically normal, giving the two conditions for a normal morphism.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [056W](https://stacks.math.columbia.edu/tag/056W) | `isNormal_of_smooth` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 18.10.5 | `isNormal_of_smooth` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Smooth/Normal.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
