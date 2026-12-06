# Finite Galois orbits over irreducible components

Module `StacksFrontier.AlgebraicGeometry.Variety.GeometricIrreducibleComponents.OrbitDecomposition`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For any field extension K of k, a geometric irreducible component fixed by the automorphisms fixing a finite intermediate field E has finite orbit (`finite_range_galoisAction_of_stabilizing`): the orbit factors through the finite set of restrictions to E. Components in a single orbit have the same image in the original scheme (`image_fst_galoisAction_component`), and the union of an orbit is invariant under the Galois action on the base change (`preimage_galoisBaseChangeMap_iUnion_orbit`).

For K a separable closure and X locally of finite type over k, the inverse image of each irreducible component is the union of one nonempty finite orbit of geometric components (`exists_finite_single_orbit_decomposition`, Tag 04KZ). Choose one component mapping to the original one. Its finite orbit union is closed and Galois-invariant, so it descends. All members have the same image, which identifies the descended set with the original component. Transitivity within the finite list follows from the group action. The module docstring also announces continuity of the Galois action on geometric components, which is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [04KZ](https://stacks.math.columbia.edu/tag/04KZ) | `exists_finite_single_orbit_decomposition` | finite_single_orbit_decomposition |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Variety/GeometricIrreducibleComponents/OrbitDecomposition.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 8 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.continuous_galoisActionOnGeometricIrreducibleComponents`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
