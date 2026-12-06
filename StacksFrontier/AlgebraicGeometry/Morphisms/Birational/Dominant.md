# Dominance from generic points

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Birational.Dominant`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`isDominant_of_genericPoints_subset_range` proves that a morphism `f : X ⟶ S` of schemes is dominant if its image contains the generic point of every irreducible component of `S`: those points are dense, so the image is dense. `IsBirational.isDominant` applies the criterion to birational morphisms, since the birational condition is surjective on the sets of generic points. No irreducibility hypothesis on the schemes is needed.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01RK](https://stacks.math.columbia.edu/tag/01RK) | `isDominant_of_genericPoints_subset_range` |  |
| [01RP](https://stacks.math.columbia.edu/tag/01RP) | `IsBirational.isDominant` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | I 2.2.9 | `IsBirational.isDominant` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Birational/Dominant.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
