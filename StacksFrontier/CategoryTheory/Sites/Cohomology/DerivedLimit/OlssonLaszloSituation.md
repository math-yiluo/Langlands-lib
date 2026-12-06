# The standing Olsson–Laszlo covering and cohomology bounds

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedLimit.OlssonLaszloSituation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`CofinalCoveringSystem` is a set of covering families of an object V such that every covering family of V is refined by one of them. `moduleCohomology` is the p-th cohomology of a sheaf of modules over an object, the p-th right derived functor of evaluation there. `OlssonLaszloSituation` (Tag 0D6R) packages a site with a sheaf of rings O, sheafification and enough injectives for O-modules, a weak Serre class A of O-modules and a set B of objects such that every object has a covering by members of B, and each V in B carries an integer bound `d_V` and a cofinal covering system on whose members the cohomology of every module of A vanishes in degrees above `d_V`.

Auxiliary lemmas on towers indexed by ℕ: `mono_limit_projection_of_monos_ge` (the projection of the limit to stage N is mono if all later transition maps are), `mono_projection_of_difference` (if `p : L ⟶ ∏ Kₙ` is killed by the difference map and a functor G preserves the product, sends p to a mono and sends the transition maps into stage N to monos, then `G(p ≫ π_N)` is mono) and `epi_map_difference` (G sends the difference map of K to an epimorphism when the difference map of `K ⋙ G` has zero cokernel). `sheafification_eval_isZero` and `sheafification_eval_mono` transfer vanishing, respectively injectivity, on the members of all distinguished coverings of V to sections of the sheafification over V.

A second module docstring in the file announces a structure for the relative situation of Tag 0D6V; it is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0D6R](https://stacks.math.columbia.edu/tag/0D6R) | `OlssonLaszloSituation` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedLimit/OlssonLaszloSituation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 45 declarations of the source file 29 are kept. The 16 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
