# Étaleness of a restriction between affine opens

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Etale.StandardEtale`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file holds a single private declaration, `etale_resLE_of_etale_appLE`, an alias of `etale_resLE_of_appLE_etale` from `StacksFrontier.AlgebraicGeometry.Morphisms.Etale.Defs`: for f : X ⟶ S and affine opens U ⊆ X and V ⊆ S with U ⊆ f⁻¹V, if the map 𝒪_S(V) → 𝒪_X(U) is étale, then so is the induced morphism U ⟶ V.

The module docstring announces standard étale morphisms of affine schemes and a characterization of étaleness at a point by standard étale restrictions; the file holds none of these.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Etale/StandardEtale.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 1 are kept. The 5 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.IsStandardEtale`, `AlgebraicGeometry.etaleAt_iff_exists_isStandardEtale_restrict`, `AlgebraicGeometry.exists_etale_affine_restrict_of_etaleAt`, `AlgebraicGeometry.isStandardEtale_iff_exists_specMap_isomorphisms`, `AlgebraicGeometry.isStandardEtale_sections_congr`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
