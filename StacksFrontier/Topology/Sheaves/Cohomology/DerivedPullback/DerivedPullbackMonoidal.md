# Derived pullback as a monoidal functor

Module `StacksFrontier.Topology.Sheaves.Cohomology.DerivedPullback.DerivedPullbackMonoidal`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : X ⟶ Y be a morphism of ringed spaces (`RingedSpace.{u, u}`). The file makes the canonical derived pullback Lf^* : D(𝒪_Y) ⥤ D(𝒪_X) a monoidal functor for the derived tensor products, at arbitrary models `HasDerivedCategory.{w}` and `HasDerivedCategory.{w'}` of the two derived categories.

## Main definitions and results

- `kFlat_pullback`: degreewise pullback f^* carries a complex of 𝒪_Y-modules that is K-flat for the sheaf tensor product to a K-flat complex of 𝒪_X-modules (from `kFlat_modulePullback_unconditional`).
- `kFlatComparison`: on the K-flat objects of the homotopy category, Lf^* agrees with degreewise pullback: an isomorphism of functors `kFlatQ ⋙ Lf^* ≅ kFlatLift f^* ⋙ kFlatQ`, whose components are the canonical comparison maps `derivedPullbackComparison`, invertible at K-flat complexes.
- `derivedPullbackMonoidal`: a `Functor.Monoidal` structure (strong monoidal) on Lf^*, where D(𝒪_Y) and D(𝒪_X) carry the derived tensor products `CochainComplex.KFlatMonoidal.derivedMonoidal` built from the K-flat resolutions `exists_kFlat_resolution` (Tag 0FPT for the monoidal structure, Tag 079U for the comparison Lf^*(K ⊗^L M) ≅ Lf^*K ⊗^L Lf^*M). It is `Functor.kFlatComputedMonoidal` applied to f^* with the monoidal structure `liftMonoidal`, whose tensorator is the comparison of Tag 01CD, and to `kFlatComparison`.

The other declarations are local instances: the monoidal, symmetric, preadditive and closed monoidal structures on sheaves of 𝒪_Z-modules for the sheaf tensor product (`monoidalModules`, `symmetricModules`, `monoidalPreadditiveModules`, `monoidalClosedModules`, `hasTensorModules`), the induced monoidal and symmetric structures on cochain complexes (`monoidalComplexes`, `symmetricComplexes`), and the two models of the derived categories restated at the spelling the derived tensor products use (`hasDerivedCategoryX`, `hasDerivedCategoryY`).

## Watch for

`derivedPullbackMonoidal` is a definition, not an instance, and its source and target monoidal structures are passed explicitly; a statement about Lf^* and ⊗^L has to name it.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/DerivedPullback/DerivedPullbackMonoidal.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
