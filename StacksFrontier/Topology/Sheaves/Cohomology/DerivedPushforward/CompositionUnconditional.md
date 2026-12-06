# The composition formula for derived pushforward, without hypothesis

Module `StacksFrontier.Topology.Sheaves.Cohomology.DerivedPushforward.CompositionUnconditional`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : X ⟶ Y and g : Y ⟶ Z be morphisms of ringed spaces (`RingedSpace.{u, u}`). The conditional composition formula of `Stacks.Cohomology.DerivedPushforwardComposition` needs `PushforwardComputesDerived`: degreewise f_* carries K-injective complexes to complexes computing Rg_*. The file proves this hypothesis for every presentation of Rg_* and every choice of derived categories, by identifying the comparison of that formula with the isomorphism `derivedPushforwardCompIso` obtained from uniqueness of right adjoints.

## Main results

- `compUnit_comp_compIso_of_adjunctions`: an abstract statement for three adjunctions on underlying categories and three on localized ones, each compatible with its comparison maps. If the composition isomorphism of the left adjoints factors through the underlying one, that of the right adjoints is coherent with transposition, and the two underlying composition isomorphisms agree (`hdeg`), then the composite comparison followed by the composition isomorphism of the right adjoints is the comparison of the composite. The proof transposes twice.
- `modulePullbackComp_hom_app_comp_counit`, with `mapHomologicalComplex_pullbackComp_hom_app_comp_counit` and `mapHomotopyCategory_pullbackComp_hom_app_comp_counit` on complexes and homotopy categories: the pushforward and pullback composition isomorphisms agree through the counits of f^* ⊣ f_*, g^* ⊣ g_* and (f ≫ g)^* ⊣ (f ≫ g)_*. This is the hypothesis `hdeg`, from the construction of `modulePullbackComp` by `leftAdjointCompIso`.
- `isIso_app_iff_quasiIso_mapHomotopyCategory`: for a right derived functor Rg with comparison αg, and a quasi-isomorphism s : M ⟶ J with J K-injective, αg is invertible at M if and only if g_*s is a quasi-isomorphism.
- `derivedPullbackCompIsoCanonical_hom_app_comp_comparison`: the composition isomorphism of derived pullbacks factors the comparison of L(f ≫ g)^* through the degreewise one.
- `derivedPushforwardCompUnit_comp_derivedPushforwardCompIso`: the comparison from degreewise pushforward along f ≫ g to Rf_* ⋙ Rg_*, followed by `derivedPushforwardCompIso`, is the comparison of R(f ≫ g)_*. Hence `isRightDerivedFunctor_comp_canonical` (Rf_* ⋙ Rg_* is a right derived functor of pushforward along f ≫ g) and `pushforwardComputesDerived_canonical`.
- `quasiIso_mapHomotopyCategory_pushforward_of_isKInjective`: for I a K-injective complex of 𝒪_X-modules and a quasi-isomorphism s from f_*I to a K-injective complex J, g_*s is a quasi-isomorphism. This statement mentions no derived category.
- `pushforwardComputesDerived`: `PushforwardComputesDerived f g Rg αg` for every right derived functor Rg with comparison αg, at arbitrary models `HasDerivedCategory` of the derived categories.

## Watch for

The results on the canonical functors `derivedPushforward` and `derivedPullback` use the standard models (a local instance); the passage to arbitrary models goes through the statement on quasi-isomorphisms. The module docstring lists the unconditional composition formula itself (Tag 0D5T); the file does not state it.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/CompositionUnconditional.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 12 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.DerivedPushforwardComposition.derivedPullbackCompIsoCanonical_hom_app_comp_comparison_general`, `Stacks.Cohomology.DerivedPushforwardComposition.isIso_derivedPushforwardComparison_unconditional`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
