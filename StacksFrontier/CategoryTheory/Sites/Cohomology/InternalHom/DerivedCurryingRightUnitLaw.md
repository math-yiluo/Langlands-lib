# The right unit law for derived currying on representatives

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.DerivedCurryingRightUnitLaw`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a ringed site `X = (C, O)` (under sheafification of abelian sheaves with `WEqualsLocallyBijective`, additivity of the sheaf tensor product in each variable and existence of all total tensor complexes), `homMap_derivedStructureSheafHomIso_inv_comp_derivedCurryIso'` specializes the middle object of the derived currying isomorphism `derivedCurryIso` to the structure sheaf in degree zero, `O[0]`, assumed K-flat (hypothesis `hO`). For an arbitrary complex `A` and a K-injective complex `I`, undoing the identification `RSheafHom(O[0], QI) ≅ QI` (`derivedStructureSheafHomIso`) inside `RSheafHom(QA, −)` and then applying derived currying is, once both ends are identified with classes of internal Hom complexes (`derivedSheafHomComparison` and `tensorHomRepresentativeIso`), the class of the map induced by the right unit isomorphism `structureSheafComplexTensorRightIso X A : Tot(A ⊗ O[0]) ≅ A`. The proof uses `derivedCurryIso_comparison`, the naturality of `derivedSheafHomComparison`, and the unit law for currying of complexes.

The module docstring also announces a variant stated with the right unitor `ρ_ A`; it is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DerivedCurryingRightUnitLaw.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 4 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSite.homMap_derivedStructureSheafHomIso_inv_comp_derivedCurryIso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
