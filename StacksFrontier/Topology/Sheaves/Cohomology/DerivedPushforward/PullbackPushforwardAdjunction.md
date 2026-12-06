# The derived pullback–pushforward adjunction relative to a resolving datum

Module `StacksFrontier.Topology.Sheaves.Cohomology.DerivedPushforward.PullbackPushforwardAdjunction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : X ⟶ Y be a morphism of ringed spaces (`RingedSpace.{u, u}`). The file constructs the unbounded derived pushforward Rf_* from K-injective resolutions, the derived pullback Lf^* from a resolving datum, and the adjunction Lf^* ⊣ Rf_* (Tag 079W). The derived categories are instance arguments `HasDerivedCategory.{w₁}` and `HasDerivedCategory.{w₂}` with independent universes.

## The pushforward side

- `isRightDerivedFunctor_of_isIso_app_isKInjective`: for an abelian category A in which every complex has a quasi-isomorphism into a K-injective complex, a functor G on a localization of K(A) at the quasi-isomorphisms, with a comparison β : F ⟶ L ⋙ G invertible at every K-injective complex, is a right derived functor of F (the converse of part of Tag 070K).
- `exists_quasiIso_isKInjective`: every complex of sheaves of modules on a ringed space has a quasi-isomorphism into a K-injective complex, as sheaves of modules form a Grothendieck abelian category.
- `pushforwardToDerivedCategory f` (degreewise f_* followed by localization) has a pointwise right derived functor (instances `pushforward_hasPointwiseRightDerivedFunctor`, `pushforward_hasRightDerivedFunctor`); `derivedPushforward f` is Rf_*, with unit `derivedPushforwardUnit f`, and `isIso_derivedPushforwardUnit_app_of_isKInjective` says that K-injective complexes compute it. No hypothesis is needed.

## The pullback side

- `pullbackOnHomotopy f`: degreewise f^* followed by localization, K(𝒪_Y) ⥤ D(𝒪_X).
- A resolving datum is a class P of objects of K(𝒪_Y) with `HasResolutions P` (every complex receives a quasi-isomorphism from one in P) and `PullbackInvertsQuasiIso f P` (degreewise f^* sends quasi-isomorphisms between complexes in P to isomorphisms of D(𝒪_X)). From it, `pullbackOnHomotopy_hasPointwiseLeftDerivedFunctor` and `pullbackOnHomotopy_hasLeftDerivedFunctor` give the left derived functor.
- Assuming `HasLeftDerivedFunctor` as an instance, `derivedPullback f` is Lf^* and `derivedPullbackComparison f` its comparison with degreewise pullback.

## The adjunction

- `homotopyPullbackPushforwardAdjunction`: K(f^*) ⊣ K(f_*) on homotopy categories, induced from f^* ⊣ f_*.
- `comp_isRightDerivedFunctor`: Rf_* ⋙ Lf^* is still a right derived functor (of degreewise pushforward followed by Lf^*); `comp_isLeftDerivedFunctor`, given a resolving datum: Lf^* ⋙ Rf_* is still a left derived functor.
- `derivedPullbackPushforwardAdjunction f P hP hinv`: Lf^* ⊣ Rf_*, obtained from Mathlib's derivation of adjunctions (`Adjunction.derived`); `derivedPullbackPushforwardAdjunction_counit_fac` relates its counit to the counit of K(f^*) ⊣ K(f_*) through the comparison maps.

## Watch for

The pullback side and the adjunction depend on a resolving datum as hypothesis; the K-flat datum that discharges it, and the resulting unconditional adjunction, are in other files. The module docstring also announces the adjunction for exact f^* and the unit compatibility; neither is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/PullbackPushforwardAdjunction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 25 declarations of the source file 20 are kept. The 5 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullbackPushforwardAdjunctionOfExact`, `Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullbackPushforwardAdjunction_unit_fac`, `Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.hasResolutions_top`, `Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.pullbackInvertsQuasiIso_top`, `Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.pullbackOnHomotopy_hasLeftDerivedFunctor_of_exact`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
