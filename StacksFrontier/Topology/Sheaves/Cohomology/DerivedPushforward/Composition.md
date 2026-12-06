# Composition of derived pushforwards on ringed spaces

Module `StacksFrontier.Topology.Sheaves.Cohomology.DerivedPushforward.Composition`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : X ⟶ Y and g : Y ⟶ Z be morphisms of ringed spaces (`RingedSpace.{u, u}`), with arbitrary models `HasDerivedCategory` of the three derived categories of sheaves of modules. A derived pushforward is given as a functor Rf between derived categories with a comparison αf from `pushforwardToDerivedCategory f` (degreewise pushforward on the homotopy category followed by localization) to `Qh ⋙ Rf`.

## Main definitions and results

- `derivedPushforwardCompUnit`: the comparison from degreewise pushforward along `f ≫ g` to `Qh ⋙ (Rf ⋙ Rg)`, made of the composition isomorphism (f ≫ g)_* ≅ f_* ⋙ g_*, αg and αf; `derivedPushforwardCompUnit_app` writes its component as that composite.
- `PushforwardComputesDerived f g Rg αg`: for every K-injective complex I of 𝒪_X-modules, αg is invertible at f_*I, that is, f_*I computes Rg_*.
- `isIso_app_of_isKInjective`: if Rf with αf is a right derived functor, αf is invertible at every K-injective complex (sheaves of modules have K-injective resolutions).
- `isRightDerivedFunctor_comp`: if Rf is a right derived functor and `PushforwardComputesDerived` holds, then `Rf ⋙ Rg` with `derivedPushforwardCompUnit` is a right derived functor of degreewise pushforward along `f ≫ g`. Rg itself need not be assumed to be a derived functor.
- `derivedPushforwardComparison`: for a right derived functor Rgf with αgf, the natural transformation `Rgf ⟶ Rf ⋙ Rg` given by the universal property.
- `isIso_derivedPushforwardComparison`: if Rf and Rgf are right derived functors and `PushforwardComputesDerived` holds, the comparison is an isomorphism, the composition formula R(f ≫ g)_* ≅ Rf_* ⋙ Rg_* (Tag 0D5T).
- `isIso_derivedPushforwardComparison_iff`: under the same instances, the comparison is an isomorphism if and only if `PushforwardComputesDerived` holds.
- `isIso_middle_of_comp`: in any category, the middle factor of a composite a ≫ b ≫ c is invertible when the composite, a and c are; it is used for the converse.

`isRightDerivedFunctor_comp` rests on the recognition of right derived functors by their values on K-injective complexes (`isRightDerivedFunctor_of_isIso_app_isKInjective`); `isIso_derivedPushforwardComparison` follows because the map given by the universal property is invertible exactly when its target is a right derived functor.

## Watch for

The composition formula here is conditional on `PushforwardComputesDerived`. The module docstring also announces the resulting natural isomorphism and a sufficient condition (pushforward preserving K-injectivity) for the hypothesis; neither is in the file. The command `export RingedSpaceModuleAdjunction (ModuleSheaves)` makes `ModuleSheaves` available in this namespace.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/Composition.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 10 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.DerivedPushforwardComposition.derivedPushforwardCompIso`, `Stacks.Cohomology.DerivedPushforwardComposition.pushforwardComputesDerived_of_isIso`, `Stacks.Cohomology.DerivedPushforwardComposition.pushforwardComputesDerived_of_isKInjective`.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
