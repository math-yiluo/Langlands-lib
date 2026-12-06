# The zero submodule sheaf

Module `StacksFrontier.CategoryTheory.Sites.Modules.IdealSubsheaf`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a sheaf of modules `M` over a sheaf of rings `R` on a site, `SheafOfModules.Submodule.zero M` is the zero submodule `⊥` as a submodule with local membership: a section whose restrictions along a covering sieve all vanish is zero, because `M` is a sheaf and hence separated. From this, `SheafOfModules.Submodule.bot_obj` shows that the bottom element of the lattice `M.Submodule` has the zero submodule of sections over every object.

The module docstring announces sheaves of ideals, their powers and their products with submodules; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Modules/IdealSubsheaf.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 40 declarations of the source file 2 are kept. The 38 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 3 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
