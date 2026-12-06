# The left unit law for derived currying on representatives

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.DerivedCurryingUnitLaw`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a ringed site `X = (C, O)` (under sheafification of abelian sheaves with `WEqualsLocallyBijective`, additivity of the sheaf tensor product in each variable and existence of all total tensor complexes), `derivedStructureSheafHomIso_inv_comp_derivedCurryIso'` puts the structure sheaf in degree zero, `O[0]`, in the first argument of the derived currying isomorphism `derivedCurryIso`. For a K-flat complex `L` (hypothesis `hL`) and a K-injective complex `I`, undoing the identification `RSheafHom(O[0], −) ≅ −` (`derivedStructureSheafHomIso`) and the comparison `derivedSheafHomComparison X L I`, then applying derived currying and `tensorHomRepresentativeIso`, gives the class of the map induced by the left unit isomorphism `structureSheafComplexTensorLeftIso X L : Tot(O[0] ⊗ L) ≅ L`. The proof uses `derivedCurryIso_comparison` (agreement with currying of complexes), cancels the inner internal Hom comparison, and finishes with the unit law for currying of complexes.

The module docstring also announces a variant stated with the left unitor `λ_ L`; it is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DerivedCurryingUnitLaw.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 2 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSite.derivedStructureSheafHomIso_inv_comp_derivedCurryIso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
