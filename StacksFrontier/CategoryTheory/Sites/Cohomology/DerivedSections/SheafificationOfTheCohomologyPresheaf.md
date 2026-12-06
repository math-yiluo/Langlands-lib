# Cohomology as sheafification of a hypercohomology presheaf

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedSections.SheafificationOfTheCohomologyPresheaf`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`derivedSectionsPresheaf` is the total right derived functor of the forgetful functor from sheaves of modules on a ringed site to presheaves of modules (assumed to exist). When sheaves of modules form a Grothendieck abelian category, its degree-q cohomology presheaf has associated sheaf the degree-q cohomology sheaf of the original derived object, naturally in it (`sheafificationCohomologyPresheafIso`). The argument uses exactness of sheafification to commute it with cohomology (`homotopySheafificationHomologyIso`), and the derived universal property: the composite comparison is invertible on K-injectives, and sheafifying the underlying presheaf of a module sheaf recovers that sheaf.

`isRightDerivedFunctor_totalRightDerived_comp` shows that, over a Grothendieck abelian category, RF ⋙ G is a right derived functor of F ⋙ G for any functor G, since the comparison is invertible on K-injective complexes; `isRightDerivedFunctor_homologyFunctor` says that cohomology on the derived category is a right derived functor of cohomology on the homotopy category. On a site in a common universe, `cohomologyPresheafEvaluationIso` reads the value over U, on underlying abelian groups, as H^q(RΓ(U, K)), using exactness of presheaf evaluation. `hypercohomologyRestriction` derives the restriction of sections along U → V before taking cohomology. The presheaf itself is not asserted to be a sheaf.

The module docstring also announces a separate definition of the cohomology presheaf, its value read on the slice site, and a description of the sheafification isomorphism through `homotopySheafificationHomologyIso`; these are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0BKV](https://stacks.math.columbia.edu/tag/0BKV) | `sheafificationCohomologyPresheafIso` | associated sheaf |
| [0BKV](https://stacks.math.columbia.edu/tag/0BKV) | `cohomologyPresheafEvaluationIso` | values on objects |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedSections/SheafificationOfTheCohomologyPresheaf.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 20 declarations of the source file 16 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.SiteCohomologyPresheaf.cohomologyPresheaf`, `Stacks.Cohomology.SiteCohomologyPresheaf.cohomologyPresheafEvaluationIso_naturality`, `Stacks.Cohomology.SiteCohomologyPresheaf.cohomologyPresheafSliceIso`, `Stacks.Cohomology.SiteCohomologyPresheaf.sheafificationCohomologyPresheafIso_comp`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
