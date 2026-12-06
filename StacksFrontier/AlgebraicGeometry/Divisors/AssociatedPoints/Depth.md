# Linear maps and equivalences on stalks

Module `StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.Depth`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism f : F ⟶ G of modules on a scheme X, `schemeStalkLinearMap` is the induced map F_x → G_x as an 𝒪_{X,x}-linear map. It is the map of underlying abelian-group stalks; linearity is checked on germs over a common neighbourhood. For an isomorphism e : F ≅ G, `schemeStalkLinearEquiv` upgrades this map to an 𝒪_{X,x}-linear equivalence, since the stalk functor preserves isomorphisms. Neither definition requires a finiteness or depth hypothesis. The isomorphism criterion from depth and associated points that the module docstring announces is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Divisors/AssociatedPoints/Depth.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 2 are kept. The 9 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.affineGerm_map`, `AlgebraicGeometry.affineSectionsMapLinear`, `AlgebraicGeometry.affine_depth_two_iff_localized`, `AlgebraicGeometry.bijective_localized_or_depth_two_of_affine`, `AlgebraicGeometry.isIso_of_bijective_schemeStalkLinearMap`, `AlgebraicGeometry.isIso_of_stalk_isIso_or_depth_two_and_not_associated`, `AlgebraicGeometry.isIso_stalkFunctor_map_iff_bijective_schemeStalkLinearMap`, `AlgebraicGeometry.localized_section_map_bijective_of_stalk_map_bijective`, `AlgebraicGeometry.schemeStalkLinearMap_germ`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
