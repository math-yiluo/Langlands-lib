# The universal property of sheafification after restriction to a slice

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.Slice.MorphismsOutOfASheafifiedPresheaf`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a module presheaf \(P\) and site object \(U\), `overPresheaf` restricts \(P\) to the slice. `overSheafifyUnit` restricts the sheafification unit, giving a map from \(P|_U\) to the presheaf underlying \((P^\#)|_U\). It is locally injective and locally surjective (instances): on underlying presheaves it is the sheafification unit whiskered with `(Over.forget U).op`, and `Over.forget U` is cocontinuous.

For a module sheaf \(N\) on the slice, `overSheafifyHomEquiv` identifies maps \((P^\#)|_U\to N\) with presheaf maps \(P|_U\to N\) by the universal property of a locally bijective map into a sheaf; this assumes `(J.over U).WEqualsLocallyBijective AddCommGrpCat`. `overSheafifyLift` is the inverse construction, and `overSheafifyLift_apply` states the factorization on sections coming from \(P\). `overSheafify_hom_ext` gives uniqueness by checking on the restricted unit.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/Slice/MorphismsOutOfASheafifiedPresheaf.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 13 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSite.overSheafifyHomEquiv_apply`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
