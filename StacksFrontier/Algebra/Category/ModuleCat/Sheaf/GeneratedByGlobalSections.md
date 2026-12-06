# Reflection of zero objects by a faithful functor

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.GeneratedByGlobalSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `G : C ⥤ D` be a faithful functor between categories with zero morphisms, preserving zero morphisms. The theorem `isZero_of_faithful` says that if `G(A)` is zero, then `A` is zero. In the target, the image of `id_A` and the image of the zero endomorphism of `A` agree because every endomorphism of a zero object agrees. Faithfulness gives `id_A = 0`, which characterizes a zero object.

The comment at the head of the file states the criterion of Tag 01AN for generation of a sheaf of modules by global sections; the file does not prove it.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/GeneratedByGlobalSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 19 declarations of the source file 1 are kept. The 18 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 7 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
