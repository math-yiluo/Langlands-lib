# Projective modules and countable generation

Module `StacksFrontier.Algebra.Module.Projective.CountablyGenerated`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For any ring R, `Module.forall_free_of_projective_iff_forall_free_of_projective_of_countable_span` says that every projective R-module is free if and only if every projective R-module admitting a countable spanning set is free. The two universal quantifiers range over modules in the same universe, independent of the universe of R. Commutativity is not assumed.

The proof `Module.CountableSpanFree.forall_free_iff` decomposes a projective module as an internal direct sum of countably generated projective submodules by Kaplansky's theorem. A countable spanning set lying in each submodule spans that submodule in its own right, so the hypothesis makes each summand free. Their direct sum is free. The docstrings also discuss projectivity results involving universally injective maps; those results are not proved here.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0590](https://stacks.math.columbia.edu/tag/0590) | `Module.forall_free_of_projective_iff_forall_free_of_projective_of_countable_span` | The equivalence, with countable generation written as a countable spanning set. |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Module/Projective/CountablyGenerated.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 4 are kept. The 6 left out are not needed by the results for which the extract is made: `Module.CountableSpanProjective.flat_of_forall_rTensor_injective`, `Module.CountableSpanProjective.lTensor_injective_of_rTensor_injective`, `Module.CountableSpanProjective.projective_of_sSupIndep_countable_span`, `Module.MvPowerSeriesSubmodule.projective_of_mvPowerSeries`, `Module.projective_of_forall_rTensor_injective_mvPowerSeries_of_exists_sSupIndep_countable_span`, `Module.projective_of_forall_rTensor_injective_of_exists_sSupIndep_countable_span`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
