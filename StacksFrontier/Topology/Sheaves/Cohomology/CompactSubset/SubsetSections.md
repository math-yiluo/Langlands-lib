# The category of open neighbourhoods of a subset

Module `StacksFrontier.Topology.Sheaves.Cohomology.CompactSubset.SubsetSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a topological space in `TopCat.{u}` and Z ⊆ X any subset.

## Main definitions and results

- `OpenNhdsSet Z`: the full subcategory of `Opens X` on the opens U with Z ⊆ U, ordered by inclusion.
- `openNhdsSetInclusion Z`: its inclusion functor into `Opens X`.
- `openNhdsSet_isCofiltered`: the instance saying that `OpenNhdsSet Z` is cofiltered. X itself is a neighbourhood, U ∩ V lies below U and V, and any two parallel morphisms agree because there is at most one morphism between two opens.

Colimits over the opposite category, such as colim_{U ⊇ Z open} F(U), are therefore filtered colimits.

## Watch for

No hypothesis on Z or X is made. The module docstring announces that, for Z quasi-compact with distinct points separated by disjoint opens of X and F a sheaf of sets, colim_{U ⊇ Z open} F(U) → Γ(Z, F|_Z) is bijective; the file does not prove it.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/CompactSubset/SubsetSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 23 declarations of the source file 3 are kept. The 20 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
