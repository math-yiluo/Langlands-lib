# Composition of derived pullbacks on ringed spaces

Module `StacksFrontier.Topology.Sheaves.Cohomology.DerivedPullback.Composition`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : X ⟶ Y and g : Y ⟶ Z be morphisms of ringed spaces (`RingedSpace.{u, u}`), with composite `f ≫ g`. Each derived pullback is given as a functor between derived categories of sheaves of modules (`ModuleSheaves`) together with a comparison ε from it, precomposed with the localization `DerivedCategory.Qh`, to degreewise pullback followed by localization (`pullbackOnHomotopy`).

## Main definitions and results

- `modulePullbackComp`: the isomorphism g^* ⋙ f^* ≅ (f ≫ g)^* of pullbacks of sheaves of modules, obtained from the composition isomorphism of pushforwards by uniqueness of left adjoints; `pullbackOnHomotopyCompIso` is the induced isomorphism on homotopy categories.
- `derivedPullbackCompCounit`: the comparison from `Qh ⋙ (Lg ⋙ Lf)` to degreewise pullback along `f ≫ g`, built from εg, εf and the isomorphism above; `derivedPullbackCompCounit_app` writes its component as that composite of three maps.
- `isIso_app_of_resolving`: if Lf with εf is a left derived functor, and Q is a class of complexes of 𝒪_Y-modules such that every complex receives a quasi-isomorphism from one in Q (`HasResolutions`) and degreewise pullback along f carries quasi-isomorphisms between complexes in Q to isomorphisms of D(𝒪_X) (`PullbackInvertsQuasiIso`), then εf is invertible at every complex in Q.
- `isIso_derivedPullbackCompCounit_app` and `isLeftDerivedFunctor_comp`: let P and Q be classes of complexes on Z and on Y with g^* carrying P into Q, εg invertible on P and εf invertible on Q. Then the composite comparison is invertible on P; if moreover P has resolutions and pullback along `f ≫ g` inverts quasi-isomorphisms between complexes in P, then `Lg ⋙ Lf` is a left derived functor of degreewise pullback along `f ≫ g`.
- `derivedPullbackCompComparison`: for a left derived functor Lgf with comparison εgf of pullback along `f ≫ g`, the natural transformation `Lg ⋙ Lf ⟶ Lgf` given by the universal property. Under the hypotheses of `isLeftDerivedFunctor_comp`, `isIso_derivedPullbackCompComparison` proves that it is an isomorphism, the composition formula of Tag 0D5S, and `derivedPullbackCompIso` is the resulting isomorphism `Lg ⋙ Lf ≅ Lgf`.

The proofs use the recognition of left derived functors by their values on a resolving class (`LeftDerivedByResolutions`) and the fact that the map induced by the universal property is invertible exactly when its source is a left derived functor.

## Watch for

The formula is conditional: the classes P and Q and the invertibility of εf and εg on them are hypotheses, and Lf and Lg need not be assumed to be derived functors. The intended classes are the K-flat complexes (Tags 06YC, 06YJ, 06YS), not supplied here. The module docstring also announces the compatibility of the isomorphism on homotopy categories with shifts and the case of two morphisms with exact pullback; the file does not contain them.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/DerivedPullback/Composition.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 10 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.DerivedPullback.Composition.commShift_pullbackOnHomotopyCompIso_hom`, `Stacks.DerivedPullback.Composition.isIso_derivedPullbackCompComparison_of_exact`, `Stacks.DerivedPullback.Composition.preservesFiniteColimits_modulePullback_comp`, `Stacks.DerivedPullback.Composition.preservesFiniteLimits_modulePullback_comp`.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
