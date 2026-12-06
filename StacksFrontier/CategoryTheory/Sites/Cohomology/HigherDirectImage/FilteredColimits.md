# A local criterion for colimits of higher direct images

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.HigherDirectImage.FilteredColimits`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `u : D ⥤ C` be a continuous functor between sites `(D, K)` and `(C, J)`, with `HasSheafify` for abelian groups on both and enough injectives in `Sheaf J Ab`, let `F : I ⥤ Sheaf J Ab` be a diagram over a small category and `p : ℕ`. Suppose every object `V` of `D` has a covering family (a `PreZeroHypercover` whose sieve is in `K V`) by objects `Vᵢ` such that the `p`-th right derived functor of sections at `u(Vᵢ)` preserves the colimit of `F`. Then `preservesColimit_rightDerived_sheafPushforwardContinuous` (Tag 0H7B, small sites) says that the `p`-th right derived functor of `u.sheafPushforwardContinuous Ab K J` preserves the colimit of `F`. The primed form `preservesColimit_rightDerived_sheafPushforwardContinuous'` proves the same for categories whose objects and morphisms lie in independent universes.

The direct image is identified with restriction along `uᵒᵖ` followed by sheafification, and its derived functor with the sheafification of the derived functor `H` of the presheaf-valued functor. On the covering objects the evaluated cocone of `H` is a colimit. A private lemma glues the locally prescribed factorization maps into a sheaf target and proves their uniqueness by locality, so sheafification carries the cocone to a colimit, although objectwise colimit preservation is not assumed away from the covering objects.

The module docstring also announces a form of the criterion for the canonical comparison morphism that is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0H7B](https://stacks.math.columbia.edu/tag/0H7B) | `preservesColimit_rightDerived_sheafPushforwardContinuous` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/HigherDirectImage/FilteredColimits.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 5 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.HigherDirectImage.isIso_colimit_post_rightDerived_sheafPushforwardContinuous`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
