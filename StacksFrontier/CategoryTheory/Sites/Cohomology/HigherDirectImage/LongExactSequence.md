# The higher direct image delta functor

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.HigherDirectImage.LongExactSequence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `u : D ⥤ C` be a continuous functor between sites `(D, J)` and `(C, K)`, and `A` an abelian category with `HasSheafify` on both sites and enough injectives in `Sheaf K A`. `higherDirectImage J K A u q` is the `q`-th right derived functor `R^q f_*` of the direct image `u.sheafPushforwardContinuous A J K : Sheaf K A ⥤ Sheaf J A`.

Given in addition choices of derived categories of `Sheaf K A` and `Sheaf J A`, `higherDirectImageDeltaFunctor` is the family `q ↦ R^q f_*` as a cohomological δ-functor (Tag 071F, second half). It is the general construction `Stacks.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives` applied to the direct image, so the connecting morphisms and the exactness of the long sequence come from there. `higherDirectImageDeltaFunctor_functor` says, by `rfl`, that its degree-`q` functor is `higherDirectImage J K A u q`.

The module docstring also announces connecting morphisms and exactness lemmas stated on their own, universality of the δ-functor and the case of sheaves of abelian groups; none of these is in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 12.2.1 | `higherDirectImage` |  |
| SGA | 4 V 5.0 | `higherDirectImage` | special case |
| EGA | 0 12.2.1 | `higherDirectImageDeltaFunctor` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/HigherDirectImage/LongExactSequence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 22 declarations of the source file 3 are kept. The 19 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 9 others belong to declarations left out.
