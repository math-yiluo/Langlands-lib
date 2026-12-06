# Finite type and empty generating families on a ringed site

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.CoherentSite`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R` be a sheaf of rings on a site with binary products. In `Stacks.SheafOfModules.Site`, `isFiniteType_of_iso` transports finite type along an isomorphism of sheaves of `R`-modules, using its forward map as an epimorphism. This uses abelian-group sheafification on the slices and the identification of weak equivalences there with locally bijective maps.

With these sheafification hypotheses also on the base, `zeroGeneratingSections` gives the empty family of generating sections for a zero sheaf, and the accompanying instance says the family is finite. The associated map is epi because any two maps out of the zero sheaf are equal.

The general-site coherence definition and closure results announced in the docstring are not stated here.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/CoherentSite.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 67 declarations of the source file 3 are kept. The 64 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 25 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 3 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
