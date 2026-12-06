# Extension of ideals on affine sections under pullback

Module `StacksFrontier.AlgebraicGeometry.Groupoids.IdealSheafComap`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For affine schemes X and Y, `ideal_comap_top_of_isAffine` computes the global ideal of I.comap f as the extension of the global ideal of I along the structure map on sections. It uses the adjunction between inverse and direct image of ideal-sheaf data. For an affine morphism and an affine open U of Y, `map_ideal_le_ideal_comap` gives the inclusion of the extended ideal in the ideal on f⁻¹U. The equality on the preimage of every affine open, announced in the module docstring, is not in this file.

The lemma `ideal_comap_ι_top` computes restriction to an affine open via its global-section isomorphism. For an isomorphism of commutative rings, `ideal_map_hom_eq_comap_inv` identifies extension along it with the inverse image along its inverse, and `ideal_map_hom_injective` shows extension along it is injective.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Groupoids/IdealSheafComap.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 5 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.IdealSheaf.ideal_comap_of_isAffineHom`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
