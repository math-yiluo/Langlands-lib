# Cocycle representatives for global internal-Hom classes

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.GlobalHomsFromCocycles`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Throughout, X is a ringed site with all three universes equal (`RingedSite.{u, u, u}`) and the standard derived category; the results comparing with the derived category also assume `HasSheafify` and `WEqualsLocallyBijective` for abelian-group sheaves.

`globalCohomologyClassEquiv` identifies the degree-n cohomology of the global sections complex of SheafHom(L, M) with the group of degree-n cohomology classes of cocycles from L to M. For a chain map f : L ⟶ M, `globalCohomologyClassOfHom` is the class of the closed degree-zero cochain of f. If I is K-injective, `sheafHomGlobalHomologyEquivDerivedCategoryHom_eq_Q_map` shows that the identification of Tag 0A94 sends a class represented by a cocycle x to `Q.map` of the chain map x names, and `sheafHomGlobalHomologyEquivDerivedCategoryHom_globalCohomologyClassOfHom` specialises this to send the class of f : L ⟶ I to `Q.map f`: the Hom-complex equivalence first reads the class as a homotopy class and localization gives the derived class.

`derivedSheafHomGlobalSectionsModelEquiv`, for I and SheafHom(A, I) both K-injective, identifies H⁰ of the derived global sections of RSheafHom(QA, QI) with H⁰ of the global sections of SheafHom(A, I). `derivedGlobalSectionsClassOfHom` and its K-flat variant `derivedGlobalSectionsClassOfHomOfKFlat` transport the class of a chain map f : A ⟶ I through this comparison; the theorems `derivedSheafHomGlobalSectionsEquivOfKInjectiveHom_derivedGlobalSectionsClassOfHom` and `derivedSheafHomGlobalSectionsEquivOfKFlat_derivedGlobalSectionsClassOfHomOfKFlat` show that the identification of Tag 08JA sends it to `Q.map f`. The K-flat version assumes A K-flat and I K-injective (plus additivity and existence assumptions on the sheaf tensor product), and gets the K-injectivity of SheafHom(A, I) from the K-flatness of A.

Under the same additivity and existence assumptions (with `HasWeakSheafify`), `curryHomComplexMap` is the cochain-level currying map Hom^•(A, SheafHom(B, D)) ⟶ Hom^•(Tot(A ⊗ B), D) on the ordinary Hom complexes; its universe lift is `curryGlobalIso` (`map_curryHomComplexMap`). `curryCohomologyClassMap` is currying of cocycles descended to cohomology classes (`curryCohomologyClassMap_mk`), and `homologyAddEquiv_curryHomComplexMap` identifies it with the map induced on homology by `curryHomComplexMap`. Applying this to closed degree-zero cochains gives `globalCohomologyClassOfHom_curryHomEquiv`: the class of the transpose `curryHomEquiv f` of f : A ⟶ SheafHom(B, D) is the image of the class of f under the map induced on global sections by the isomorphism of Tag 0A90.

The module docstring also announces that the class of the identity goes to the identity; those statements are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/GlobalHomsFromCocycles.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 22 declarations of the source file 20 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSite.derivedSheafHomGlobalSectionsEquivOfKInjectiveHom_derivedGlobalSectionsClassOfHom_id`, `AlgebraicGeometry.RingedSite.sheafHomGlobalHomologyEquivDerivedCategoryHom_globalCohomologyClassOfHom_id`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
