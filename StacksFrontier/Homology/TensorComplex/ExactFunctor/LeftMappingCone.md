# Left tensor products and mapping cones

Module `StacksFrontier.Homology.TensorComplex.ExactFunctor.LeftMappingCone`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In a preadditive monoidal category C, fixing a cochain complex G and totalizing G ⊗ − commutes with mapping cones. The ambient assumptions include a zero object, binary biproducts, additivity of tensor in both variables, and existence of total tensor complexes for every pair.

- `TleftCochain_mappingCone_iso` identifies Tot(G ⊗ Cone φ) with Cone(Tot(id_G ⊗ φ)) for any cochain map φ : K ⟶ L.
- `TleftCochain_mapTriangle_triangle_iso` upgrades that comparison to the standard cone triangles of cochain complexes. `Tleft_mapTriangle_triangleh_iso` gives the corresponding isomorphism in the homotopy category.
- `Tleft_mapTriangle_distinguished` proves that the descended `Tleft G`, with `TleftCommShift G`, sends distinguished triangles to distinguished triangles.

The forward and inverse maps use the inclusions and projections for the two summands of the cone, and their composites are checked degreewise. The triangle comparison matches the cone inclusion and the connecting map, then descends through the homotopy quotient, where each distinguished triangle is isomorphic to a standard cone triangle.

In bidegree (p, q), where p is the degree of G, both maps use (−1)ᵖ on the shifted K-summand and sign +1 on the L-summand. The connecting map uses the second-variable shift comparison `mapBifunctorShift₂Iso` with the same sign.

The distinguished-triangle result is a special case of SGA 4, XVII, 7.3.3. The Stacks references are [Tag 06Y8](https://stacks.math.columbia.edu/tag/06Y8) and [Tag 0FNG](https://stacks.math.columbia.edu/tag/0FNG).

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 XVII 7.3.3 | `Tleft_mapTriangle_distinguished` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/TensorComplex/ExactFunctor/LeftMappingCone.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
