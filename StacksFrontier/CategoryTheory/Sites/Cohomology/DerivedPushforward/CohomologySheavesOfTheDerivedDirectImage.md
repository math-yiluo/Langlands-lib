# Cohomology sheaves and objectwise hypercohomology of derived pushforward

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedPushforward.CohomologySheavesOfTheDerivedDirectImage`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism `f : RingedSite.Hom X Y` of ringed sites (one universe `u` throughout) and an object K of the unbounded derived category D(O_X), `derivedPushforwardCohomologyPresheaf` is the degree-i cohomology of the presheaf of sections complex of Rf_*K, in its derived form. `higherDirectImageIsoSheafifyCohomologyPresheaf` identifies its associated sheaf with Hⁱ(Rf_*K) via the sheafification comparison, naturally in K.

`derivedPushforwardCohomologyPresheafEvaluationIso` reads its value at V as Hⁱ(RΓ(V, Rf_*K)) on underlying abelian groups. If degreewise f_* preserves K-injective complexes (hypothesis `h093Y`), `cohomologyOverObjectPushforwardIso` compares this with Hⁱ(RΓ(u(V), K)), where u is the continuous functor of sites. `derivedPushforwardCohomologyPresheafSourceValueIso` composes the two evaluations. The K-injective hypothesis is used for the source-value comparison, not for merely identifying the associated sheaf. The docstrings refer to a flat case, in which `h093Y` is discharged, that is not in the file. They also refer to hypothesis-free forms named `…General`, and to a statement of the whole of Tag 0D6I, `cohomologySheavesOfTheDerivedDirectImage`, in a module `CohomologySheavesOfTheDerivedDirectImageUnconditional.lean`; none of these is present.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPushforward/CohomologySheavesOfTheDerivedDirectImage.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 5 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.UnboundedHigherDirectImageOnSites.cohomologyOverObjectPushforwardIsoOfFlat`, `Stacks.Cohomology.UnboundedHigherDirectImageOnSites.derivedPushforwardCohomologyPresheafSourceValueIsoOfFlat`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
