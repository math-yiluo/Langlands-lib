# The derived-Hom extension–restriction isomorphism

Module `StacksFrontier.Homology.HomComplex.RHom.BaseChange.ModelRestrictScalars`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a map of commutative rings `f : R →+* A` and any total left-derived extension of scalars F (given with its comparison), `derivedHomRestrictScalarsNatIso` (Stacks 0E1V, 0E1W) is a natural isomorphism of bifunctors on D(R)ᵒᵖ × D(A) between RHom_R(K, res J) and res RHom_A(FK, J), regarded in the derived category over R, with RHom the scalar-transported derived internal Hom in independent ring and module universes. It is contravariant in K and covariant in J.

The construction has three steps, first with rings and modules in one universe.

- `derivedHomChangeOfRingsModelIso`: for K-flat `K`, K-injective `J` over A, K-injective `I` over R and a quasi-isomorphism q : res J ⟶ I, the isomorphism obtained from the quasi-isomorphism `homComplexChangeOfRingsMap` of Hom complexes, using `homModelIso` to identify RHom with Hom complexes. By `derivedHomChangeOfRingsModelIso_hom_eq` it does not depend on the choice of `I` and `q`.
- `modelRestrictScalarsNatIso`: descent of these isomorphisms along the localization of the homotopy categories of K-flat and K-injective complexes, an isomorphism between the bifunctors `homRestrictSource f` and `homRestrictTarget f F`. `modelRestrictScalarsNatIso_hom_app` shows that its component at such representatives is `derivedHomChangeOfRingsModelIso`.
- Transport to the lifted rings `ULift R → ULift A` through the scalar equivalences, using `scalarRestrictionIso` (restriction of scalars commutes with the scalar lifts) and the uniqueness of left adjoints to compare F with the derived tensor change of rings.

This is the extension–restriction comparison, not the map that extends both arguments. The module docstring also announces a computation of the descended isomorphism by the localized Hom-complex comparison, which the file does not hold.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0E1V](https://stacks.math.columbia.edu/tag/0E1V) | `derivedHomRestrictScalarsNatIso` | the change-of-rings isomorphism for derived hom |
| [0E1W](https://stacks.math.columbia.edu/tag/0E1W) | `derivedHomRestrictScalarsNatIso` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/HomComplex/RHom/BaseChange/ModelRestrictScalars.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 45 declarations of the source file 35 are kept. The 10 left out are not needed by the results for which the extract is made: `Stacks.DerivedHom.BaseChange.homClassesMap_precomp`, `Stacks.DerivedHom.BaseChange.homClassesMap_precomp_bijective`, `Stacks.DerivedHom.BaseChange.homClassesMap_precomp_toHom`, `Stacks.DerivedHom.BaseChange.homComplexChangeOfRingsMap_naturality`, `Stacks.DerivedHom.BaseChange.homComplex_precomp_postcomp_naturality`, `Stacks.DerivedHom.BaseChange.instIsLeftAdjointModuleCatRestrictScalars_stacksFrontier`, `Stacks.DerivedHom.BaseChange.instIsLeftAdjointModuleCatRestrictScalars_stacksFrontier_1`, `Stacks.DerivedHom.BaseChange.instIsRightAdjointModuleCatRestrictScalars_stacksFrontier`, `Stacks.DerivedHom.BaseChange.instIsRightAdjointModuleCatRestrictScalars_stacksFrontier_1`, `Stacks.DerivedHom.BaseChange.modelRestrictScalarsNatIso_hom_app_eq_homComplex`.
- 3 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
