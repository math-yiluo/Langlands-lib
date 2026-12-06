# Sheafification in a larger module universe

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LargeModuleUniverse`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a topological space Y in universe `u`, `Stacks.LargeModuleUniverse.hasSheafify` supplies sheafification on its open-set site for abelian groups in universe `max u v`. The proof restricts the forgetful functor’s filtered-colimit preservation to the size of the covers. The instance `wEqualsLocallyBijective` identifies maps inverted by sheafification with locally bijective maps: it applies the result on an equivalent small model in the larger universe and transports it back.

These are the hypotheses used by Mathlib’s abelian structure for sheaves of modules in universe `max u v` over a sheaf of rings in universe `u`. The module docstring also announces filtered colimits, AB5, a separator criterion for enough injectives and a free module construction in the larger universe; none of these is in this file.

Reference: [Stacks Project, Tag 0DWR](https://stacks.math.columbia.edu/tag/0DWR) is cited for the comparison that needs this change of universe, not proved here.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/LargeModuleUniverse.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 2 are kept. The 14 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
