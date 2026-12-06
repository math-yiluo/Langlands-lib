# A countable directed subsystem computing the same colimit

Module `StacksFrontier.RingTheory.Module.DirectLimit.Countable`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R` be a ring that is `w`-small, `J` a nonempty directed preorder in any universe, `F : J ⥤ ModuleCat.{w} R` and `c` a colimit cocone on `F`. Assume that for every `i` there is `u : i ⟶ j` such that `F.map u` factors through `F.map v` for every `v : i ⟶ k` (condition (3) of Stacks 059E), and that `c.pt` is spanned by a countable set. `ModuleCat.exists_countable_directedOn_isColimit_whisker` (Stacks 059W) gives a nonempty countable directed subset `s ⊆ J` such that the restriction of `c` to `s` is still a colimit cocone. `Stacks.DirectLimit.CountableSubsystem.solution` is the same statement, of which the first is a restatement.

The proof chooses indices carrying the countably many generators and closes this set, by countably many steps, under pairwise upper bounds and the choice `i ↦ j` of the hypothesis. On the resulting `s` the legs are jointly surjective, and an element of `F i` killed by the leg is killed by a transition map inside `s`; these two facts make the restricted cocone a colimit. That an element killed by a leg is killed by some transition map is shown with an injective object of `ModuleCat.{w} R` detecting nonzero elements, which is where smallness of `R` is used. The selected subsystem need not be cofinal in `J`.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [059W](https://stacks.math.columbia.edu/tag/059W) | `ModuleCat.exists_countable_directedOn_isColimit_whisker` | Mittag-Leffler as 059E (3); finite presentation of the members is unused |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Module/DirectLimit/Countable.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
