# Right tensor products and mapping cones

Module `StacksFrontier.Homology.TensorComplex.ExactFunctor.RightMappingCone`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Totalizing the tensor product with a fixed cochain complex G on the right commutes with taking cones. The setup is a preadditive monoidal category with additive tensor in each variable, a zero object, binary biproducts, and total tensor complexes for every pair.

- `TrightCochain_mappingCone_iso` gives Tot(Cone φ ⊗ G) ≅ Cone(Tot(φ ⊗ id_G)) for any cochain map φ : K ⟶ L.
- `TrightCochain_mapTriangle_triangle_iso` identifies the image of the standard cone triangle with the cone triangle of the image map on cochain complexes. `Tright_mapTriangle_triangleh_iso` proves the corresponding comparison in the homotopy category.
- `Tright_mapTriangle_distinguished` shows that `Tright G`, with the shift datum `TrightCommShift G`, preserves all distinguished triangles in that homotopy category.

The cone maps are built from the projections and inclusions of its two summands, with inverse identities checked on the individual bidegrees. Compatibility with the triangle maps allows the comparison to pass through the homotopy quotient, and preservation of distinguished triangles follows because each is isomorphic to a standard cone triangle.

The shifted source summand is in the first tensor variable. Both maps use sign +1 on that summand, and the connecting map uses the first-variable shift comparison `mapBifunctorShift₁Iso`.

The distinguished-triangle result is a special case of SGA 4, XVII, 7.3.3.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 XVII 7.3.3 | `Tright_mapTriangle_distinguished` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/TensorComplex/ExactFunctor/RightMappingCone.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
