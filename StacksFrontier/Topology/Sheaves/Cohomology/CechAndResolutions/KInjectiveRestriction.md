# Restricting a derived direct image to an open subspace

Module `StacksFrontier.Topology.Sheaves.Cohomology.CechAndResolutions.KInjectiveRestriction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Consider a pullback square of ringed spaces (`RingedSpace.{u, u}`, hypothesis `IsPullback i g f j`) with f : X → Y, g : U → V and open immersions i : U → X, j : V → Y. `derivedPushforwardRestrictIso` is a natural isomorphism Rf_* ⋙ Rj^* ≅ Ri^* ⋙ Rg_* of functors D(𝒪_X) → D(𝒪_V), i.e. (Rf_*E)|_V ≅ Rg_*(E|_U) naturally in E (Tag 08FE). The four derived functors (on unbounded derived categories) are arbitrary, each with a unit and an `IsRightDerivedFunctor` instance, as are the `HasDerivedCategory` instances.

## Main results

- `pushforwardRestrictMap` is the base change map f_* ⋙ j^* → i^* ⋙ g_* of any commutative square, the transpose under j^* ⊣ j_* of the unit f_*M → f_*i_*i^*M followed by f_*i_* ≅ j_*g_*. `pushforwardRestrictMap_isIso` proves it invertible for the square above; `pushforwardRestrictHomotopyMap` and `pushforwardRestrictHomotopyIso` are their versions on homotopy categories.
- `openImmersionModulePullback_preservesHomology` and `openImmersionModulePullback_preservesKInjective`: pullback along an open immersion is exact and preserves K-injective complexes, by reduction through `openImmersionRangeIso` to an open subspace, where `openInclusionModulePullbackIso` identifies pullback with restriction, and to an isomorphism (`modulePullbackIso_isEquivalence`).
- `chosenRightDerivedUnit_isIso_of_preservesHomology`: the unit of any right derived functor of an exact functor is an isomorphism; `derivedRestrictionUnit_isIso` applies it to pullback along an open immersion.
- `isIso_of_isIso_on_kInjectives`, `isRightDerivedFunctor_of_isIso_on_kInjectives` and `composite_isRightDerivedFunctor` assume K-injective resolutions of all complexes of A. A transformation of functors out of D(A), or a unit Φ → Qh ⋙ R for Φ on K(A), invertible at K-injective complexes is then invertible, respectively makes R a right derived functor of Φ. For additive F : A → B, G : B → C, RF ⋙ RG with the composite unit is a right derived functor of K(F) ⋙ K(G) if RF is one of F and αG : K(G) ⋙ Qh → Qh ⋙ RG is invertible at F(I) for each K-injective I; RG need not be a right derived functor of G.
- On an open immersion i: `openImmersionRestrictionData` (restriction along i, left adjoint to i_*), `openImmersionPullback_counit_isIso` (i^*i_*M ≅ M), `openImmersion_unit_app_isIso` (M → i_*i^*M is invertible on sections over opens inside i(U)), `openImmersionPullback_map_isIso`, and `openImmersion_range_eq_preimage` (in the square, the image of i is f⁻¹ of the image of j).

## Proof

By `composite_isRightDerivedFunctor` both composites are right derived functors of the composites on homotopy categories: complexes of modules on X and on U have K-injective resolutions, the unit of Rj^* is invertible as j^* is exact, and that of Rg_* is invertible at K-injective complexes, which i^* preserves. `pushforwardRestrictHomotopyIso` then induces the derived isomorphism by uniqueness of right derived functors.

## Watch for

The module docstring announces that on K-injective representatives the isomorphism is induced by the base change map; the file does not prove it.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08FE](https://stacks.math.columbia.edu/tag/08FE) | `derivedPushforwardRestrictIso` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/CechAndResolutions/KInjectiveRestriction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 34 declarations of the source file 31 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.derivedPushforwardRestrictIso_isCanonical`, `Stacks.Cohomology.pushforwardRestrictHomotopyIso_hom`, `Stacks.Cohomology.sheaf_exists_kInjective_resolution`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
