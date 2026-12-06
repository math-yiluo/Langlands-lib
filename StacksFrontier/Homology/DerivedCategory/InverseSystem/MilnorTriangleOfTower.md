# Recognizing the Milnor triangle of a tower

Module `StacksFrontier.Homology.DerivedCategory.InverseSystem.MilnorTriangleOfTower`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A cone over an inverse sequence is compatible with all transitions if its maps are compatible with successive transitions, by composition (`comp_map_of_comp_map_succ`). In a pretriangulated category with the product of the tower terms, a compatible family from X gives a map into the product annihilated by the Milnor difference map. Representable exactness of the triangle of a derived limit of the tower (which exists) factors it through that derived limit. `exists_distTriang_milnor_of_isIso`: if every comparison from X to such a derived limit respecting the projections is an isomorphism, the distinguished triangle transports to X, with first arrow the product lift of the family and middle arrow the difference map.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/DerivedCategory/InverseSystem/MilnorTriangleOfTower.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
