# Finiteness over a dense open

Module `StacksFrontier.AlgebraicGeometry.Morphisms.QuasiFinite.FiniteOverDenseOpen`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`AlgebraicGeometry.exists_dense_open_isFinite_of_quasiFinite` gives a dense open U of the target over which a locally finite type, locally quasi-finite, quasi-compact morphism is finite. Over affine target, choose a dense separated open of the quasi-compact source and remove the closure of the image of its complement, which is nowhere dense. On the resulting open the morphism is separated and the finite-fibre criterion supplies finite restrictions near each generic point. Finiteness is local on the target, so the neighbourhoods and then the dense opens from the affine charts can be united.

`exists_dense_open_isFinite` treats a locally finite type morphism `f : X ⟶ Y` when each scheme has finitely many component generic points and the inverse image of the set of generic points of Y is exactly that of X. It suffices that f be quasi-compact **or** separated. In the quasi-compact case one first shrinks away the non-quasi-finite locus near all target generic points and uses the preceding result. In the separated case, a finite affine source neighbourhood of the fibre is closed in the source over the corresponding target neighbourhood. After excluding other target component generic points, that closed neighbourhood contains the dense set of source generic points in the relevant restriction and so equals the entire inverse image.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [03I1](https://stacks.math.columbia.edu/tag/03I1) | `exists_dense_open_isFinite_of_quasiFinite` |  |
| [03HZ](https://stacks.math.columbia.edu/tag/03HZ) | `exists_dense_open_isFinite_of_quasiFinite` | the whole content of the remark: the alternative to Tag 02NW that it states, namely that a quasi-finite morphism is finite over a dense open of the target, whose proof the remark defers to Tag 03I1 |
| [0BAI](https://stacks.math.columbia.edu/tag/0BAI) | `exists_dense_open_isFinite` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 1 IV 6.3 | `exists_open_component_neighborhood` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/QuasiFinite/FiniteOverDenseOpen.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
