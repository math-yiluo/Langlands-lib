# Derived pullback along the identity and along an isomorphism

Module `StacksFrontier.Topology.Sheaves.Cohomology.DerivedPullback.AlongAnIsomorphism`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X and Y be ringed spaces in `RingedSpace.{u, u}`, with derived categories of modules in the standard model. For f : X ⟶ Y write Lf^* : D(𝒪_Y) ⥤ D(𝒪_X) for `derivedPullback f`.

## Main definitions and results

- `mapHomotopyCategoryIso` and `mapHomotopyCategoryIdIso`: an isomorphism of additive functors between preadditive categories induces one on homotopy categories, and the identity functor induces the identity.
- `pullbackOnHomotopyIdIso X`: termwise pullback along 𝟙 X followed by localization is isomorphic to the localization functor.
- `derivedPullbackIdIso X`: L(𝟙 X)^* ≅ 𝟭. As termwise pullback along 𝟙 X is isomorphic to the identity, the identity of D(𝒪_X) is a left derived functor of it; uniqueness of left derived functors concludes.
- `derivedPullback_eq_of_eq`: equal morphisms have equal derived pullbacks.
- `derivedPullbackHomInvIso e`: for an isomorphism e : X ≅ Y, L(e.hom)^* ⋙ L(e.inv)^* ≅ 𝟭 on D(𝒪_Y), from the composition isomorphism `derivedPullbackCompIsoCanonical`, the equality e.inv ≫ e.hom = 𝟙 Y and the identity case.

The module docstring also announces the other round trip and the equivalence D(𝒪_Y) ≌ D(𝒪_X); the file holds neither.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/DerivedPullback/AlongAnIsomorphism.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 6 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.DerivedPullbackAlongIso.derivedPullbackEquivalence`, `Stacks.Cohomology.DerivedPullbackAlongIso.derivedPullbackInvHomIso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
