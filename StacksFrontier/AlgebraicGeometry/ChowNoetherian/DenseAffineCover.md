# A finite affine cover with a common dense open

Module `StacksFrontier.AlgebraicGeometry.ChowNoetherian.DenseAffineCover`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For any scheme, `genericPointOfComponent` chooses the generic point of an irreducible component, and `genericPointOfComponent_isGeneric` says that its closure is that component. For a Noetherian scheme, `exists_affineOpen_mem_and_genericPoints` gives each point an affine open neighbourhood containing the generic points of all irreducible components: there are finitely many components, so Stacks 01ZX (an affine open through a point and the generic points of finitely many prescribed components) applies.

By quasi-compactness, `exists_finite_dense_affine_open_cover` chooses finitely many such neighbourhoods covering the scheme, together with an open U contained in each of them and dense. U is their intersection: it is open and contains the generic point of every component, so its closure contains every component. The common dense open need not itself be affine.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 3 VIA 3.2.1 | `exists_affineOpen_mem_and_genericPoints` | more general |
| SGA | 3 VIA 3.2.1 | `exists_finite_dense_affine_open_cover` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ChowNoetherian/DenseAffineCover.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
