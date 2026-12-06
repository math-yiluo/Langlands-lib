# Generic points and component finiteness under flat morphisms

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.FlatCodimensionZero`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`mem_genericPoints_of_flat` proves that a flat morphism of schemes f : X ⟶ Y carries a generic point of an irreducible component of X to a generic point of an irreducible component of Y: a flat morphism is generalizing, and a generalizing map carries generic points to generic points.

This is the representable case of Stacks Project Tag 0GMC, which is the second conclusion of Tag 0GMD. `finite_irreducibleComponents_of_flat_locallyOfFiniteType` proves its first conclusion: for a flat morphism locally of finite type, if every quasi-compact open of the target has finitely many irreducible components, the same holds on the source. This is the finiteness condition of Tag 0BB1 for schemes.

`genericPoint_mem_fiber_of_genericPoint` regards any generic point of the source as generic in the fibre over its image. For a flat, locally finite type morphism between affine schemes, `finite_genericPoints_of_flat_locallyOfFiniteType_affine` injects the generic points of the source into the union of the generic-point sets of the fibres over target generic points. These fibres are affine and Noetherian. Thus a finite set of target generic points gives a finite set upstairs. On a quasi-compact source open the proof takes a finite cover by affine charts over target affines, applies the affine result, and uses `finite_irreducibleComponents_of_finite_open_cover` to finish.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0GMC](https://stacks.math.columbia.edu/tag/0GMC) | `mem_genericPoints_of_flat` | representable case |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 2.1.8 | `genericPoint_mem_fiber_of_genericPoint` | partial, special case |
| EGA | IV 18.10.6 | `finite_irreducibleComponents_of_flat_locallyOfFiniteType` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Normalization/FlatCodimensionZero.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
