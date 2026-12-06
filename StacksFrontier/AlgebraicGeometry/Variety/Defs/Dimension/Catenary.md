# Catenarity for schemes locally of finite type over a field

Module `StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Catenary`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A scheme locally of finite type over a field is catenary, in the sense of catenarity of the order of irreducible closed subsets (`IrreducibleClosedsCodim.IsCatenarySpace`): this is `AlgebraicGeometry.isCatenarySpace_of_locallyOfFiniteType_over_field`. The result is local on affine opens. The field is universally catenary, being Cohen–Macaulay of full support, so the coordinate rings of affine opens, finitely generated algebras over it, are catenary. The affine comparison uses the order correspondence between irreducible closed sets of a spectrum and prime ideals, reversing inclusion.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0A21](https://stacks.math.columbia.edu/tag/0A21) | `isCatenarySpace_of_locallyOfFiniteType_over_field` | catenary |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 5.1.1 | `isCatenarySpace_of_ring_isCatenary` | 5.1.1.4 |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Variety/Defs/Dimension/Catenary.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
