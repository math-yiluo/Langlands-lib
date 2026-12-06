# Restriction of modules to an open subscheme

Module `StacksFrontier.AlgebraicGeometry.ProjInvertibleLocus.Restriction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an open U of a scheme X and an 𝒪_X-module M, `restrictIsoOverEquiv` identifies the restriction of M along U ↪ X with the image of `M.over U` (the module on the restricted site `Over U`) under the open-subscheme equivalence. Given an isomorphism `M.over U ≅ 𝒪|_{Over U}`, `restrictIsoUnitOfOverIsoUnit` and `pullbackIsoUnitOfOverIsoUnit` give trivializations of the restriction and of the pullback along `U.ι`, since the equivalence takes the unit to the unit and restriction and pullback are naturally isomorphic. Hence `isInvertible_pullback_of_iso_unit`: the pullback is tensor-invertible.

For a morphism φ : M → N whose restriction to the restricted site is an isomorphism, `isIso_restrictFunctor_map_of_isIso_over` shows that its restriction to the open subscheme is an isomorphism.

The module docstring also announces a restriction-functor form of the invertibility result, the pullback form of the morphism result, and a lemma splitting `pullbackIsoUnitOfOverIsoUnit`; these are not in the file.

Stacks Project, Tag 01CS and Tag 01MU.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjInvertibleLocus/Restriction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 5 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.ProjInvertibleLocus.isInvertible_restrictFunctor_of_iso_unit`, `Stacks.AlgebraicGeometry.ProjInvertibleLocus.isIso_pullback_map_of_isIso_over`, `Stacks.AlgebraicGeometry.ProjInvertibleLocus.pullbackIsoUnitOfOverIsoUnit_hom`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
