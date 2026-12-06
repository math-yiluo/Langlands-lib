# Left and right tensoring as triangulated functors

Module `StacksFrontier.Homology.TensorComplex.ExactFunctor.IsTriangulated`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a fixed cochain complex G, tensoring on either side gives a triangulated endofunctor of the homotopy category. The ambient category is preadditive and monoidal with a zero object, binary biproducts, and an additive tensor in each variable. The total tensor complex must exist for every pair of cochain complexes.

`main_left` gives a `CommShift ℤ` datum and `Functor.IsTriangulated` for `Tleft G`, which totalizes G ⊗ F. `main_right` gives the corresponding result for `Tright G`, which totalizes F ⊗ G. The two comparisons use the shift data for their respective tensor positions.

The proofs choose `TleftCommShift` and `TrightCommShift` and apply the preservation of distinguished triangles proved using the respective mapping-cone isomorphisms. The functors already come with descent from cochain complexes via preservation of homotopy.

Both results refer to SGA 4, XVII, 7.3.3 as special cases. [Stacks Project, Tag 06Y8](https://stacks.math.columbia.edu/tag/06Y8), [Tag 0FNG for the shift comparison](https://stacks.math.columbia.edu/tag/0FNG).

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [06Y8](https://stacks.math.columbia.edu/tag/06Y8) | `main_left` |  |
| [06Y8](https://stacks.math.columbia.edu/tag/06Y8) | `main_right` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 XVII 7.3.3 | `main_left` | special case |
| SGA | 4 XVII 7.3.3 | `main_right` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/TensorComplex/ExactFunctor/IsTriangulated.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
