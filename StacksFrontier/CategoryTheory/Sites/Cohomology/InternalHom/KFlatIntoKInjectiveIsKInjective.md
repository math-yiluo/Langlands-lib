# K-injectivity of Hom from a K-flat complex

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.KFlatIntoKInjectiveIsKInjective`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`isKInjective_sheafHomComplex_of_isKFlat` says that for a K-flat complex L and a K-injective complex I of modules on a ringed site X with all three universes equal (`RingedSite.{u, u, u}`), the internal Hom complex SheafHom(L, I) is K-injective. It assumes `HasSheafify` and `WEqualsLocallyBijective` for abelian-group sheaves, additivity of the sheaf tensor product in each variable, and that every pair of complexes has the total tensor complex (`HasMapBifunctor`).

The proof applies `isKInjective_sheafHomComplex_of_curryIso`, which derives the statement from an isomorphism SheafHom(K, SheafHom(L, I)) ≅ SheafHom(Tot(K ⊗ L), I) for every complex K, to the currying isomorphism `sheafHomTensorCurryIso` of Tag 0A90.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0A96](https://stacks.math.columbia.edu/tag/0A96) | `isKInjective_sheafHomComplex_of_isKFlat` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/KFlatIntoKInjectiveIsKInjective.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
