# Ring-sheaf isomorphisms are flat maps

Module `StacksFrontier.CategoryTheory.Sites.SemiRepresentable.Family.Flat`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The theorem `isFlatMap_of_isIso` shows that an isomorphism of sheaves of commutative rings is a flat map, on a site with `HasWeakSheafify J AddCommGrpCat` and `J.WEqualsLocallyBijective AddCommGrpCat`. Restriction of scalars along such an isomorphism identifies the target's structure module with the source's, and this module is flat because its tensor functor is isomorphic to the identity. The file also gives `presheafRestrictScalarsIdIso`, identifying restriction of scalars along the identity of a presheaf of rings with the identity functor. The module docstring announces as its main result the flatness of the morphism of ringed topoi induced by a morphism of semi-representable objects; that result is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/SemiRepresentable/Family/Flat.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 6 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSite.familyMorphism_isFlat`.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
