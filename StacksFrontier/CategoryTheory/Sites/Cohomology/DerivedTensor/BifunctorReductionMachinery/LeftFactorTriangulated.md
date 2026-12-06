# Triangulated totalization with a fixed left factor

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.BifunctorReductionMachinery.LeftFactorTriangulated`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a bifunctor additive in both variables, fix a cochain complex G in the first slot and totalize in the second. The construction assumes zero objects and binary biproducts in all three categories (`bifunctorPhi_isTriangulated` only in the varying and target ones) and existence of the totals for all pairs of complexes.

The comparison `bifunctorMappingConeIso` identifies totalization against the cone of a map with the cone of its totalized map. The inclusions and projections are compared by transporting cochains summandwise. The shift comparison identifies the connecting maps, giving `bifunctorMapTriangleIso` for the cone triangles and `bifunctorPhi_mapTrianglehIso` after passing to homotopy categories. Since distinguished triangles are isomorphic to cone triangles, `bifunctorPhi_isTriangulated` proves triangulatedness for the descended functor with its specified shift structure.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 XVII 1.1.7 | `bifunctorPhi_isTriangulated` | partial |
| SGA | 4½ Etat_0 1.3.3 | `bifunctorPhi_isTriangulated` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/BifunctorReductionMachinery/LeftFactorTriangulated.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
