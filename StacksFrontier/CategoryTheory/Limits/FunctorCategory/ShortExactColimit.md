# Evaluation detects isomorphisms in a functor category

Module `StacksFrontier.CategoryTheory.Limits.FunctorCategory.ShortExactColimit`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`CategoryTheory.jointlyReflectIsomorphisms_evaluation`: for any categories D and A, the evaluation functors `(evaluation D A).obj d`, d in D, jointly reflect isomorphisms; that is, a natural transformation of functors `D ⥤ A` whose component at every object is an isomorphism is an isomorphism. It is Mathlib's `NatIso.isIso_of_isIso_app` in this form.

The module docstring announces results on short exact sequences of functors `D ⥤ A`, for A abelian, and on their colimits; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Limits/FunctorCategory/ShortExactColimit.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 1 are kept. The 3 left out are not needed by the results for which the extract is made: `CategoryTheory.Limits.colim.shortExact_mapShortComplex`, `CategoryTheory.ShortComplex.exact_of_app`, `CategoryTheory.ShortComplex.shortExact_of_app`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
