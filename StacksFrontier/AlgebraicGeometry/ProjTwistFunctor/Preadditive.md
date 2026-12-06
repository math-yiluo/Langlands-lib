# Additivity of the tensor product of module presheaves

Module `StacksFrontier.AlgebraicGeometry.ProjTwistFunctor.Preadditive`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a presheaf R of commutative rings on a category C, the instance `Stacks.ProjTwistFunctor.monoidalPreadditive` shows that the objectwise tensor product of presheaves of R-modules is additive in each variable. In particular, tensoring a morphism with the identity of a fixed module presheaf preserves sums and zero morphisms.

The four whiskering laws are checked componentwise using the corresponding laws for tensor products in `ModuleCat` over each value of R.

The modules and rings live in the same universe, as required by Mathlib’s monoidal structure on the presheaf category. The universes of the site are independent of the ring universe.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjTwistFunctor/Preadditive.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
